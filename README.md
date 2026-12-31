# Boston’s unramified Fontaine–Mazur conjecture for positive characteristic coefficients

**Yufan Luo**

## Theorem 1.3

[Download the Lean 4.19.0 sources for Theorem 1.3](BUFM-lean419.zip)
([direct download](https://github.com/yufanluo-math/BUFM-positive-characteristic/raw/refs/heads/main/BUFM-lean419.zip)).

Open the enclosed README and `audit/INPUTS.md` to locate all six
inputs to the conditional proof `BUFM.Theorem13.via_origins`. The
statement is in `Thm13Statement.lean`. The combined result for all
pro-p rings additionally assumes the rational p-adic case of the
unramified Fontaine–Mazur conjecture. The two Lean endpoint reports
are in `audit/`. Their outputs have been reproduced using previously
built dependencies. A further full build from source is in progress.

## Uniform detection of kernels

[Download the Lean 4.37.1 project](BUFM-Palomar.zip)
([direct download](https://github.com/yufanluo-math/BUFM-positive-characteristic/raw/refs/heads/main/BUFM-Palomar.zip)).

This project isolates Lemma 16.2 and the reduction of Boston’s conjecture
to the two coefficient cases. Its comparison covers these two results only.
See the included `audit/README.md` for the local kernel checks.

Both source packages have the Apache License 2.0. The packages contain
the build instructions, source inventories and dependency pins.
Yufan Luo directed the work. ChatGPT and Codex assisted with the
research, exposition, implementation and checking.
