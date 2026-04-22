/* memsweep.c - conventional memory read sweep with simple graph
 *
 * Reads detected conventional memory in configurable chunks.
 * Each chunk is read repeatedly in a tight loop, and elapsed time
 * is accumulated into 64K buckets.
 *
 * Output includes:
 *   - raw PIT counts
 *   - approximate milliseconds
 *   - ratio vs bucket 0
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
#define DEFAULT_PASSES      8U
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

static unsigned long g_bucket_counts[MAX_BUCKETS];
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

static unsigned long counts_to_ms(unsigned long counts)
{
    return (counts + 596UL) / 1193UL;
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

static unsigned long read_chunk_repeated(unsigned long linear_addr, unsigned bytes_this_chunk)
{
    unsigned seg, ofs;
    unsigned char far* p;
    unsigned pass;
    unsigned i;
    unsigned long sum;

    seg = (unsigned)(linear_addr >> 4);
    ofs = (unsigned)(linear_addr & 0x0FUL);
    p = (unsigned char far*)MK_FP(seg, ofs);

    sum = 0UL;

    for (pass = 0; pass < g_inner_passes; ++pass)
    {
        for (i = 0; i < bytes_this_chunk; ++i)
            sum += (unsigned long)p[i];
    }

    return sum;
}

static void run_sweep(void)
{
    unsigned i;
    unsigned long addr;
    unsigned bucket;
    unsigned bytes_this_chunk;
    unsigned long remain;
    TIMERSTAMP t0, t1;
    unsigned long counts;
    unsigned long sum;
    unsigned long next_report;

    for (i = 0; i < g_num_buckets; ++i)
    {
        g_bucket_counts[i] = 0UL;
        g_bucket_sum[i] = 0UL;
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

        timer_now(&t0);
        sum = read_chunk_repeated(addr, bytes_this_chunk);
        timer_now(&t1);

        counts = timer_diff_counts(&t0, &t1);

        g_bucket_counts[bucket] += counts;
        g_bucket_sum[bucket] += sum;

        if (addr >= next_report)
        {
            unsigned long start_addr;
            unsigned long end_addr;

            start_addr = ((unsigned long)bucket) << 16;
            end_addr = start_addr + 0xFFFFUL;
            if (end_addr >= g_max_addr)
                end_addr = g_max_addr - 1UL;

            cprintf("Bucket %u  %05lXh-%05lXh\r\n",
                bucket,
                start_addr,
                end_addr);

            next_report += BUCKET_SIZE;
        }
    }
}

static void print_results(void)
{
    unsigned i;
    unsigned long start_addr, end_addr;
    unsigned long ms0;
    unsigned long ms;
    unsigned long max_counts;
    unsigned long ratio100;

    max_counts = 0UL;
    for (i = 0; i < g_num_buckets; ++i)
    {
        if (g_bucket_counts[i] > max_counts)
            max_counts = g_bucket_counts[i];
    }
    ms0 = counts_to_ms(g_bucket_counts[0]);

    cprintf("\r\n");
    cprintf("MEMSWEEP RESULTS\r\n");
    cprintf("----------------\r\n");
    cprintf("Version      : %d.%d\r\n", MEMSWEEP_VERSION_MAJOR, MEMSWEEP_VERSION_MINOR);
    cprintf("Detected RAM : %u KB conventional\r\n", g_conv_kb);
    cprintf("Chunk size   : %u bytes\r\n", g_chunk_size);
    cprintf("Inner passes : %u\r\n", g_inner_passes);
    cprintf("Buckets      : %u (64K each)\r\n", g_num_buckets);
    cprintf("Range        : 00000h-%05lXh\r\n", g_max_addr - 1UL);
    cprintf("\r\n");

    cprintf("Bucket  Address Range     PITs        mS    Ratio\r\n");
    cprintf("------  -------------  ----------   ------  -----\r\n");

    for (i = 0; i < g_num_buckets; ++i)
    {
        start_addr = ((unsigned long)i) << 16;
        end_addr = start_addr + 0xFFFFUL;
        if (end_addr >= g_max_addr)
            end_addr = g_max_addr - 1UL;

        ms = counts_to_ms(g_bucket_counts[i]);

        if (ms0 != 0UL)
            ratio100 = ((ms * 100UL) + (ms0 / 2UL)) / ms0;
        else
            ratio100 = 0UL;

        cprintf("%3u      %05lX-%05lX  %10lu %8lu  %2lu.%02lu\r\n",
            i,
            start_addr,
            end_addr,
            g_bucket_counts[i],
            ms,
            ratio100 / 100UL,
            ratio100 % 100UL);
    }

    cprintf("\r\n");
    cprintf("Ratio is relative to bucket 0.\r\n");
    cprintf("Around 1.00 means same speed as bucket 0.\r\n");
    cprintf("Higher ratio means slower reads.\r\n");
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
    cprintf("Buckets      : %u of 64K\r\n", g_num_buckets);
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