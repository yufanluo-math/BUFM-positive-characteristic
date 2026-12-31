# Reading the conditional theorem

The formal target is [`BUFM.Theorem13.Statement`](../Thm13Statement.lean#L113-L120).
In informal notation the proof has the following type.

```text
Λ  : LocalLanglands.Family    (a family of data)
hL : GeometricTransferRest    (depends on the preceding choices)
hr : CMAttachment
A  : FrobeniusPotential
g  : TaylorAway
e  : TaylorEvenAway
────────────────────────────────────────────────────────────────
BUFM.Theorem13.Statement
```

These abbreviated lines give the heads of the parameter types. The parameters
are dependent, and one parameter can include many assertions. In particular
the number six does not count publications or individual lemmas. The exact
declaration is generated in [Thm13Origins](../Thm13Origins.lean#L810-L830).
To see the entire type in Lean, import `Thm13Origins` and run
`#check @BUFM.Theorem13.via_origins`. The question of constructing
the six arguments remains separate from checking the implication.

## What each argument asks for

1. [Local Langlands data](../CoreBatch10887.lean#L612-L629). The input
   assigns data at the finite primes of number fields. The package specifies
   the correspondence on classes, properties of the assignment and the
   character law. It is used with the reciprocity system fixed by the
   development.
2. [Transfer and compatibility](../Thm13Multiplicity.lean#L29-L36).
   The conjunction includes covariance under change of fields, the duality
   law and the existence of local product data with the stated projection
   for the definite group. It is stronger than a bare assertion that
   transfer exists.
3. [CM attachment](../CoreBatch19341.lean#L264-L282). The input includes
   normalized Weil–Deligne data, labelled weights, comparison at coefficient
   primes and the indicated polarization clause. Several requirements are
   phrased using [SeenFrobenius](../CoreBatch16182.lean#L1249). The
   quantifiers and the order of the witnesses matter.
4. [Potential automorphy](../CoreBatch16185.lean#L164-L199). Under the
   specified odd-prime, image, local, Hodge and polarization hypotheses,
   this asks for the indicated automorphic realization with Frobenius
   compatibility after a Galois extension linearly disjoint from a prescribed
   finite Galois extension. The auxiliary odd-prime condition occurs inside
   this input. The conclusion of Theorem 1.3 also includes 2.
5. [Odd rank](../Thm13Center.lean#L688-L730). The constructors specify
   systems on the pencils, an explicit condition on the Fermat fibre, trace
   identities and the [comparison away from the origin](../Thm13Center.lean#L563)
   for the indicated split coefficient primes.
6. [Even rank](../Thm13Origins.lean#L704-L726). The corresponding data
   include the explicit central-fibre condition, trace identities and the
   [off-centre period condition](../Thm13Origins.lean#L460) for the family
   with reversal. The two parity hypotheses have different quantifiers.

## Precise coefficient and ramification conditions

* [Finite primes](../BUFM/Statement.lean) are nonzero prime ideals in the
  ring of integers. The [ramification condition](../CoreBatch10507.lean#L131-L133)
  uses ramification index one. The old and new Mathlib APIs express the
  same condition with different argument lists.
* [Admissible layers](../Thm13Statement.lean#L27-L47) impose both the finite
  and real conditions. [The layer criterion](../Thm13Statement.lean#L81-L89)
  characterizes containment in the compositum for a finite Galois layer.
  At a real prime in the allowed set, a real embedding may become complex.
* The ring and the number field may belong to different universes. The
  coefficient ring is assumed complete for its maximal ideal. Its residue
  field is finite of characteristic p. The extra condition `ringChar A ≠ 0`
  permits prime-power characteristic and nilpotents. There is no residual
  irreducibility or determinant assumption.

## How the full-coefficient implication is checked

[BostonAll](../BostonAll.lean#L20-L33) defines the rational test and the
all-coefficient assertion. [UniformKernel](../UniformKernel.lean) detects
the kernel of a representation by reduction modulo a power of p.
[BostonFromOrigins](../BostonFromOrigins.lean) composes the reduction with
the conditional positive-characteristic result.
[AuditBoston](../AuditBoston.lean) compares the first six parameter types
and both conclusions and checks that the only remaining parameter for
the combined theorem is the rational test. See the [type report](AuditBoston.txt)
and the [individual axiom lists](BostonFromOrigins.txt).

An axiom check measures dependencies of the proof term after abstraction
over its hypotheses. It does not construct arguments for any of them.
The smaller [main branch](https://github.com/yufanluo-math/BUFM-positive-characteristic/tree/main)
isolates the kernel lemma and the passage from the two coefficient cases.
Neither branch imports an external formalization of the unramified
Fontaine–Mazur conjecture.
