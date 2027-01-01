# Performance and stability

These are historical measurements of the original Windows v1.0 source, not benchmarks of the privacy-adjusted public variant. The developer subsequently reported successful installation, data migration and uninstall/reinstall checks. The automated reports themselves mark interactive checks as pending; those checks were separate manual activities.

## Test environment

- Windows 11; Python 3.14.5; Qt/PySide6 6.12.1; chess 1.11.2; psutil 7.2.2.
- Short probe: 30 cycles in 80.22 seconds.
- Long probe: 240 cycles in approximately eight hours.

| Metric | Eight-hour probe |
|---|---:|
| Median warm startup | 669.22 ms |
| Median profile switch | 21.09 ms |
| Median simulated archive fetch/recovery | 132.01 ms |
| Median review workload | 1785.30 ms |
| Median Coach open/close | 127.76 ms |
| RSS after warmup | 79.11 MiB |
| RSS at end | 70.55 MiB |
| Remaining child processes | 0 |
| Worst observed idle UI gap | 793.54 ms |

The probe completed with no remaining engine child processes. These results show stability under the tested workload, not a guarantee of leak-free operation under all conditions. The archive workload is simulated and is not a live network latency benchmark.

## Reproduction caveat

The included historical probe checks the exact original source hashes and Windows engine hash. The public app.py differs intentionally, so the probe cannot certify this version unchanged. A new baseline and runtime regression run are required before claiming public-variant test results. Raw personal data and raw local reports are not included.
