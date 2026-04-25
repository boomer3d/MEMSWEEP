/* memsweep.c - conventional memory read sweep with simple graph
 *
 * Reads detected conventional memory in configurable chunks.
 * Each chunk is read repeatedly in a tight loop, and elapsed time
 * is accumulated into 64K buckets.
 *
 *
 * Turbo C 2.0 compatible
 * 7-bit ASCII only
 */

#include <dos.h>
#include <conio.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MEMSWEEP_VERSION_MAJOR  1
#define MEMSWEEP_VERSION_MINOR  0
#define MAX_BUCKETS         16U
#define DEFAULT_CHUNK_SIZE  1024U
#define DEFAULT_PASSES      1U
#define BUCKET_SIZE         0x10000UL

typedef struct TIMERSTAMP_tag
{
    unsigned long ticks;
    unsigned pit;
} TIMERSTAMP;

static unsigned g_chunk_size = DEFAULT_CHUNK_SIZE;
static unsigned g_inner_passes = DEFAULT_PASSES;
static unsigned long g_max_addr = 0UL;
static unsigned g_num_buckets = 0U;
static unsigned g_conv_kb = 0U;

static unsigned long g_cold_bucket_counts[MAX_BUCKETS];
static unsigned long g_warm_bucket_counts[MAX_BUCKETS];

static unsigned long g_bucket_sum[MAX_BUCKETS];

static unsigned pit_read0(void)
{
    unsigned char lo, hi;

    outp(0x43, 0x00);
    lo = (unsigned char)inp(0x40);
    hi = (unsigned char)inp(0x40);

    return ((unsigned)hi << 8) | (unsigned)lo;
}

static unsigned long bios_ticks_stable(void)
{
    volatile unsigned long far* p;
    unsigned long a, b;

    p = (volatile unsigned long far*)MK_FP(0x40, 0x6C);

    do
    {
        a = *p;
        b = *p;
    } while (a != b);

    return a;
}

static void timer_now(TIMERSTAMP* ts)
{
    unsigned long t1, t2;
    unsigned p;

    for (;;)
    {
        t1 = bios_ticks_stable();
        p = pit_read0();
        t2 = bios_ticks_stable();

        if (t1 == t2)
        {
            ts->ticks = t1;
            ts->pit = p;
            return;
        }
    }
}

static unsigned long timer_diff_counts(const TIMERSTAMP* a, const TIMERSTAMP* b)
{
    unsigned long ca, cb;

    ca = a->ticks * 65536UL + (65535UL - (unsigned long)a->pit);
    cb = b->ticks * 65536UL + (65535UL - (unsigned long)b->pit);

    if (cb >= ca)
        return cb - ca;

    return 0UL;
}

static unsigned detect_conventional_kb(void)
{
    union REGS r;

    r.x.ax = 0;
    int86(0x12, &r, &r);
    return r.x.ax;
}

static int starts_with_icase(const char* s, const char* pat)
{
    char a, b;

    while (*pat != '\0')
    {
        a = *s++;
        b = *pat++;

        if (a >= 'a' && a <= 'z')
            a = (char)(a - 'a' + 'A');
        if (b >= 'a' && b <= 'z')
            b = (char)(b - 'a' + 'A');

        if (a != b)
            return 0;
    }

    return 1;
}

static int parse_unsigned_arg(const char* s, unsigned* out_value)
{
    unsigned long v;
    char* endp;

    if (s == NULL || *s == '\0')
        return 0;

    v = strtoul(s, &endp, 10);
    if (*endp != '\0')
        return 0;

    if (v == 0UL)
        return 0;

    if (v > 65535UL)
        return 0;

    *out_value = (unsigned)v;
    return 1;
}

static int parse_args(int argc, char** argv)
{
    int i;
    unsigned v;

    for (i = 1; i < argc; ++i)
    {
        if (starts_with_icase(argv[i], "/C:") || starts_with_icase(argv[i], "-C:"))
        {
            if (!parse_unsigned_arg(argv[i] + 3, &v))
                return 0;
            g_chunk_size = v;
        }
        else if (starts_with_icase(argv[i], "/P:") || starts_with_icase(argv[i], "-P:"))
        {
            if (!parse_unsigned_arg(argv[i] + 3, &v))
                return 0;
            g_inner_passes = v;
        }
        else if (strcmp(argv[i], "/?") == 0 || strcmp(argv[i], "-?") == 0)
        {
            return 0;
        }
        else
        {
            return 0;
        }
    }

    if (g_chunk_size == 0U)
        return 0;

    if (g_inner_passes == 0U)
        return 0;

    return 1;
}

static void print_usage(void)
{
    cprintf("MEMSWEEP v%d.%d\r\n", MEMSWEEP_VERSION_MAJOR, MEMSWEEP_VERSION_MINOR);
    cprintf("Written By: Matt Kaustinen (matt@boomerlabs)\r\n");
    cprintf("\r\n");
    cprintf("Usage:\r\n");
    cprintf("  MEMSWEEP [/C:n] [/P:n]\r\n");
    cprintf("\r\n");
    cprintf("Options:\r\n");
    cprintf("  /C:n   Chunk size in bytes (default %u)\r\n", DEFAULT_CHUNK_SIZE);
    cprintf("  /P:n   Inner passes per chunk (default %u)\r\n", DEFAULT_PASSES);
    cprintf("\r\n");
    cprintf("Example:\r\n");
    cprintf("  MEMSWEEP /C:2048 /P:12\r\n");
    cprintf("\r\n");
}

static int init_memory_layout(void)
{
    unsigned long bytes;
    unsigned long rounded_buckets;

    g_conv_kb = detect_conventional_kb();
    if (g_conv_kb == 0U)
        return 0;

    bytes = (unsigned long)g_conv_kb * 1024UL;
    g_max_addr = bytes;

    rounded_buckets = (bytes + (BUCKET_SIZE - 1UL)) / BUCKET_SIZE;
    if (rounded_buckets == 0UL)
        rounded_buckets = 1UL;

    if (rounded_buckets > (unsigned long)MAX_BUCKETS)
        rounded_buckets = (unsigned long)MAX_BUCKETS;

    g_num_buckets = (unsigned)rounded_buckets;

    return 1;
}

/* -------------------------------------------------------------------- */
/* TIMING / REPORT HELPERS                                               */
/* -------------------------------------------------------------------- */

#define PIT_HZ 1193182UL

static unsigned long counts_to_us(unsigned long counts)
{
    /* Rounded integer microseconds */
    return (counts * 1000000UL + (PIT_HZ / 2UL)) / PIT_HZ;
}

static unsigned long counts_to_ms(unsigned long counts)
{
    /* Rounded integer milliseconds */
    return (counts * 1000UL + (PIT_HZ / 2UL)) / PIT_HZ;
}


static unsigned long calc_ns_per_byte(unsigned long milliseconds, unsigned long numbytes)
{
   if (numbytes == 0UL)
        return 0UL;

    /* Prescale to avoid overflow */
    numbytes = numbytes / 100UL;
    return (milliseconds * 10000UL + (numbytes / 2UL)) / numbytes;
}

static void print_fixed_2(unsigned long v100)
{
    cprintf("%3lu.%02lu", v100 / 100UL, v100 % 100UL);
}

/* -------------------------------------------------------------------- */
/* ADDRESS / READ HELPERS                                                */
/* -------------------------------------------------------------------- */

static unsigned char far* linear_to_far_ptr(unsigned long linear_addr)
{
    return (unsigned char far*)MK_FP((unsigned)(linear_addr >> 4),
        (unsigned)(linear_addr & 0x0FUL));
}

static unsigned char read_chunk_once_ptr(unsigned char far* p, unsigned bytes_this_chunk)
{
    /*
    register unsigned n16;
    register unsigned tail;
    */

    register unsigned char sum = 0;
    register unsigned  n16 = bytes_this_chunk >> 4;
    /*
    tail = bytes_this_chunk & 0x0F;
    */
    while (n16--)
    {
        sum += (*p++);
        sum += (*p++);
        sum += (*p++);
        sum += (*p++);
        sum += (*p++);
        sum += (*p++);
        sum += (*p++);
        sum += (*p++);
        sum += (*p++);
        sum += (*p++);
        sum += (*p++);
        sum += (*p++);
        sum += (*p++);
        sum += (*p++);
        sum += (*p++);
        sum += (*p++);
    }
    /*
    while (tail--)
        sum += (unsigned long)(*p++);
    */
    return sum;
}

static unsigned char read_chunk_repeated_ptr(unsigned char far* base, unsigned bytes_this_chunk)
{
    register unsigned pass;
    register unsigned n16;
    /*
    register unsigned tail;
    */
    unsigned char far* p;
    unsigned char sum = 0UL;

    for (pass = 0; pass < g_inner_passes; ++pass)
    {
        p = base;
        n16 = bytes_this_chunk >> 4;
        /*
        tail = bytes_this_chunk & 0x0F;
        */
        while (n16--)
        {
            sum += (*p++);
            sum += (*p++);
            sum += (*p++);
            sum += (*p++);
            sum += (*p++);
            sum += (*p++);
            sum += (*p++);
            sum += (*p++);
            sum += (*p++);
            sum += (*p++);
            sum += (*p++);
            sum += (*p++);
            sum += (*p++);
            sum += (*p++);
            sum += (*p++);
            sum += (*p++);
        }
        /*
        while (tail--)
            sum += (unsigned long)(*p++);
        */
    }

    return sum;
}

/* -------------------------------------------------------------------- */
/* GLOBAL ACCUMULATORS                                                   */
/* -------------------------------------------------------------------- */

/* Existing:
 *   g_cold_bucket_counts[]
 *   g_warm_bucket_counts[]
 *   g_bucket_sum[]
 *
 * Add these:
 */
static unsigned long g_cold_bucket_bytes[16];
static unsigned long g_warm_bucket_bytes[16];

/* -------------------------------------------------------------------- */
/* SWEEP                                                                 */
/* -------------------------------------------------------------------- */

static void run_sweep(void)
{
    unsigned i;
    unsigned long addr;
    unsigned bucket;
    unsigned bytes_this_chunk;
    unsigned long remain;
    unsigned char far* p;
    TIMERSTAMP cold_t0, cold_t1;
    TIMERSTAMP warm_t0, warm_t1;
    unsigned long counts;
    unsigned char cold_sum;
    unsigned char warm_sum;
    unsigned long next_report;

    for (i = 0; i < g_num_buckets; ++i)
    {
        g_cold_bucket_counts[i] = 0UL;
        g_warm_bucket_counts[i] = 0UL;
        g_bucket_sum[i] = 0UL;

        g_cold_bucket_bytes[i] = 0UL;
        g_warm_bucket_bytes[i] = 0UL;
    }

    next_report = 0UL;

    for (addr = 0UL; addr < g_max_addr; addr += (unsigned long)g_chunk_size)
    {
        bucket = (unsigned)(addr >> 16);
        if (bucket >= g_num_buckets)
            break;

        remain = g_max_addr - addr;
        if (remain >= (unsigned long)g_chunk_size)
            bytes_this_chunk = g_chunk_size;
        else
            bytes_this_chunk = (unsigned)remain;

        p = linear_to_far_ptr(addr);

        timer_now(&cold_t0);
        cold_sum = read_chunk_once_ptr(p, bytes_this_chunk);
        timer_now(&cold_t1);

        timer_now(&warm_t0);
        warm_sum = read_chunk_once_ptr(p, bytes_this_chunk);
        timer_now(&warm_t1);

        counts = timer_diff_counts(&cold_t0, &cold_t1);
        g_cold_bucket_counts[bucket] += counts;
        g_cold_bucket_bytes[bucket] += (unsigned long)bytes_this_chunk;

        counts = timer_diff_counts(&warm_t0, &warm_t1);
        g_warm_bucket_counts[bucket] += counts;
        g_warm_bucket_bytes[bucket] += (unsigned long)bytes_this_chunk; /* *(unsigned long)g_inner_passes; */

        g_bucket_sum[bucket] += cold_sum + warm_sum;

        if (addr >= next_report)
        {
            unsigned long start_addr;
            unsigned long end_addr;

            start_addr = ((unsigned long)bucket) << 16;
            end_addr = start_addr + 0xFFFFUL;
            if (end_addr >= g_max_addr)
                end_addr = g_max_addr - 1UL;

            cprintf("Segment %u  %05lXh-%05lXh\r\n",
                bucket,
                start_addr,
                end_addr);

            next_report += BUCKET_SIZE;
        }
    }
}

/* -------------------------------------------------------------------- */
/* RESULTS                                                               */
/* -------------------------------------------------------------------- */

static void print_results(void)
{
    unsigned i;
    unsigned long cold_ms, warm_ms, warm_ms0;
    unsigned long cold_ns_read_100, warm_ns_read_100;
    unsigned long cold_ns_byte_100, warm_ns_byte_100;
    unsigned long start_addr, end_addr;
    unsigned long warm_ratio;

    cprintf("\r\n");
    cprintf("MEMORY SWEEP RESULTS\r\n");
    cprintf("--------------------\r\n");
    cprintf("Inner passes : %u\r\n", g_inner_passes);
    cprintf("Chunk size   : %u bytes\r\n", g_chunk_size);
    cprintf("\r\n");

    cprintf("Segment  Address Range   Milliseconds  NanoSec/byte   Relative\r\n");
    cprintf("                         Cold   Warm   Cold   Warm   Performance\r\n");
    cprintf("------  --------------  ------ ------  -----  -----  ------------\r\n");

    warm_ms0 = counts_to_ms(g_warm_bucket_counts[0]);

    for (i = 0; i < g_num_buckets; ++i)
    {
        start_addr = ((unsigned long)i) << 16;
        end_addr = start_addr + 0xFFFFUL;
        if (end_addr >= g_max_addr)
            end_addr = g_max_addr - 1UL;

        cold_ms = counts_to_ms(g_cold_bucket_counts[i]);
        warm_ms = counts_to_ms(g_warm_bucket_counts[i]);

        if (warm_ms0 != 0UL)
            warm_ratio = ((warm_ms * 100UL) + (warm_ms0 / 2UL)) / warm_ms0;
        else
            warm_ratio = 0UL;

        cold_ns_byte_100 = calc_ns_per_byte(cold_ms, g_cold_bucket_bytes[i]);
        warm_ns_byte_100 = calc_ns_per_byte(warm_ms, g_warm_bucket_bytes[i]);

        cprintf("%3u     %05lXh-%05lXh   %5lu  %5lu",
            i, start_addr, end_addr, cold_ms, warm_ms);

        cprintf("   %3lu  %3lu", cold_ns_byte_100, warm_ns_byte_100);

        cprintf("    %2lu.%02lu\r\n", warm_ratio / 100UL, warm_ratio % 100UL);
    }
}

int main(int argc, char** argv)
{
    if (!parse_args(argc, argv))
    {
        clrscr();
        print_usage();
        return 1;
    }

    if (!init_memory_layout())
    {
        clrscr();
        cprintf("Unable to detect conventional memory.\r\n");
        return 1;
    }

    clrscr();

    cprintf("MEMSWEEP v%d.%d\r\n", MEMSWEEP_VERSION_MAJOR, MEMSWEEP_VERSION_MINOR);
    cprintf("Written By: Matt Kaustinen (matt@boomerlabs)\r\n");
    cprintf("\r\n");
    cprintf("Detected RAM : %u KB conventional\r\n", g_conv_kb);
    cprintf("Sweep range  : 00000h-%05lXh\r\n", g_max_addr - 1UL);
    cprintf("Segments     : %u of 64K\r\n", g_num_buckets);
    cprintf("Chunk size   : %u bytes\r\n", g_chunk_size);
    cprintf("Inner passes : %u\r\n", g_inner_passes);
    cprintf("\r\n");
    cprintf("Press any key to begin...\r\n");
    getch();

    clrscr();
    cprintf("Running sweep...\r\n");
    cprintf("\r\n");

    run_sweep();

    cprintf("\r\nDone.\r\n");
    print_results();

    return 0;
}