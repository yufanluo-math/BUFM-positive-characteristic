# Verification record

The project uses Lean 4.19.0 (commit `6caaee842e94`) and Mathlib revision
`c44e0c8ee63ca166450922a373c7409c5d26b00b`.

## Checked implications

* [Theorem 1.3](../Thm13Statement.lean#L112-L120) follows from the
  [six specified inputs](INPUTS.md).
* The [combined result](../BostonFromOrigins.lean#L16-L36) assumes the
  same six inputs and the rational p-adic case of the unramified
  Fontaine–Mazur conjecture. No proof of that additional input is imported.

[AuditBoston](../AuditBoston.lean) checks the two conclusions, universes,
ordered dependent parameters and axiom sets. See the [type report](AuditBoston.txt)
and [individual axiom lists](BostonFromOrigins.txt). These statements are
conditional. The axiom lists concern the implications.

## Coverage of the source check

The distribution contains 3,780 proof modules. All source digests and
the six recorded import closures have been checked. The import closure
of `Thm13Origins` has 3,486 modules and that of `BostonFromOrigins` has
3,493. The closure of `BostonAll` (2,440 modules) has been built from source.

In a second check of the endpoints, Lean elaborated `Thm13Origins`,
`BostonFromOrigins` and `AuditBoston` from the distributed sources with
`--trust=0 -s65536 -j1 -DautoImplicit=false`. The last two reports matched
the archived output byte for byte. This check reused earlier project
objects for some imports. A separate full build from the distributed proof
sources is in progress. No independent-kernel check of this branch is claimed.

For the build and audit commands, see the [reproduction instructions](../README.md).
The comparison on [main](https://github.com/yufanluo-math/BUFM-positive-characteristic/tree/main)
has a different scope and toolchain.
