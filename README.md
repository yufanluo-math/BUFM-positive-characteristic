# Boston’s unramified Fontaine–Mazur conjecture for positive characteristic coefficients

**Yufan Luo** · [Hexagon 2612.13189v1](https://hexagonmath.org/2612.13189v1) · [PDF](https://hexagonmath.org/pdf/2612.13189v1)

[Theorem 1.3](https://hexagonmath.org/pdf/2612.13189v1#page=2) · [Conditional Lean verification](https://hexagonmath.org/pdf/2612.13189v1#page=8) · [Lemma 16.2](https://hexagonmath.org/pdf/2612.13189v1#page=80) · [Proof of Corollary 1.4](https://hexagonmath.org/pdf/2612.13189v1#page=81)

## Theorem 1.3

The [Lean 4.19.0 branch](https://github.com/yufanluo-math/BUFM-positive-characteristic/tree/lean419) contains the conditional proof
of Theorem 1.3 for all ranks, including $p=2$ and arbitrary residual representations.
Start with the [statement](https://github.com/yufanluo-math/BUFM-positive-characteristic/blob/lean419/Thm13Statement.lean#L112-L120),
the [six inputs](https://github.com/yufanluo-math/BUFM-positive-characteristic/blob/lean419/audit/INPUTS.md) and the
[proof](https://github.com/yufanluo-math/BUFM-positive-characteristic/blob/lean419/Thm13Origins.lean#L811-L829).
The [combined theorem](https://github.com/yufanluo-math/BUFM-positive-characteristic/blob/lean419/BostonFromOrigins.lean#L16-L36)
also takes the rational $p$-adic case as a hypothesis.
See the [build record](https://github.com/yufanluo-math/BUFM-positive-characteristic/blob/lean419/audit/STATUS.md) for this branch.

## Uniform detection of kernels

The default branch uses **Lean 4.37.1** and **Mathlib 4.37.1**. It isolates the
kernel argument and the reduction to two coefficient cases for separate verification.

Fix a prime $p$ and a topological group $G$. Suppose that every continuous
finite-dimensional representation of $G$ over $\mathbf Q_p$ has finite
image. Let $A$ be a complete Noetherian commutative local ring with finite
residue field of characteristic $p$, equipped with its maximal ideal topology.
There is an integer $a\ge 2$ such that

$$
  \ker(\rho\bmod p^a A)=\ker\rho
$$

for every $n$ and every continuous representation
$\rho:G\to\mathrm{GL}_n(A)$. The exponent can be chosen from $A$ alone.
This is Lemma 16.2 of *Boston’s unramified Fontaine–Mazur conjecture for
positive characteristic coefficients*. It applies also to rings with
nilpotents, to $p=2$ and to groups that are not compact.

## The two results on this branch

Read [Challenge.lean](Challenge.lean) for the complete statements. It imports
only Mathlib. [Solution.lean](Solution.lean) proves both statements using the
development in [BUFM](BUFM/). The two proof holes in the Challenge are
intentional. Solution has no dependency on that file.

| Lean theorem | Mathematical content |
| --- | --- |
| `BUFM.uniform_kernel` | The assertion above, with the exponent quantified before the rank and the representation. |
| `BUFM.of_tests` | `PositiveCase → RationalCase → Boston`. This proves the implication to Conjecture 1.2 in Corollary 1.4, using only the rational part of Conjecture 1.1. |

For the arithmetic application, take a number field $K$ and a finite set $S$
of primes of $K$ containing no prime above $p$. The group $G_{K,S}$ is the
Galois group of the maximal extension of $K$ unramified outside $S$, with
its Krull topology. The formal definition uses the compositum of the finite
Galois layers with ramification index one away from $S$ in which every real
prime outside $S$ stays real. Infinite primes may belong to $S$.

* `PositiveCase` is Theorem 1.3. It asserts finiteness for all such $G_{K,S}$
  and all $A$ of nonzero characteristic, including characteristic $p^b$.
* `RationalCase` is the assertion over $\mathbf Q_p$ for these same groups.
  The rational representations use an arbitrary finite index type in
  Lean's first universe.
* `Boston` allows every $A$ as above, whatever its characteristic. The
  statement places no restriction on the residual representation.

**Scope.** Both coefficient tests are hypotheses on this branch. No external
proof of the unramified Fontaine–Mazur conjecture is imported. The comparison
covers the two results in the table. It does not cover the six-input proof
or the converse direction of Corollary 1.4.

## Proof

1. **A quotient detecting one entry.** Choose $a\ge2$ for which the
   annihilators of $p^a$ and $p^{a+1}$ agree. If $0\ne x\in p^a A$, then
   $p^j x\ne0$ for all $j$. Pass to a quotient $B$ by an ideal maximal
   among those avoiding all these elements. With $d$ the image of $x$,
   every nonzero ideal of $B$ contains some $p^j d$. In particular,
   multiplication by $p$ is injective. The annihilator of $d$ is prime
   and every element of it is nilpotent. By the principal ideal theorem
   and prime avoidance, the radical of $pB$ is the maximal ideal.
   See [Separating.lean](BUFM/Separating.lean).
2. **Restriction of scalars.** The quotient $B/pB$ is finite. Completeness
   lifts generators to a finite generating set over $\mathbf Z_p$.
   Torsion-freeness gives a finite free module. Multiplication on this
   module embeds $B$ into a matrix algebra. Replacing each matrix entry by
   a block and extending scalars gives an injective representation over
   $\mathbf Q_p$. The radical calculation ensures continuity. See
   [FreeOrder](BUFM/FreeOrder.lean), [Topology](BUFM/Topology.lean) and
   [RationalTest](BUFM/RationalTest.lean).
3. **Torsion.** Every finite-order matrix congruent to the identity modulo
   $p^2$ over $B$ is the identity. For an order prime to $p$, the geometric
   sum is a unit. For order $p$, this sum is $p$ times a unit and $p$ is
   regular. Induction gives the general case. If an element of the reduced
   kernel had a nonzero entry in its difference from the identity, the
   preceding construction would preserve that entry over $B$. The rational
   test and the torsion argument give a contradiction. See
   [SmallTorsion](BUFM/SmallTorsion.lean) and [UniformKernel](BUFM/UniformKernel.lean).
4. **Application.** The ring $A/p^a A$ is nonzero, complete, local,
   Noetherian and of positive characteristic, with the original residue
   field. Apply `PositiveCase` to the reduced representation. Equality of
   kernels proves finiteness of the original image.

## Reproduce locally

Install the toolchain named in [lean-toolchain](lean-toolchain) with Elan.
Run these commands from the project root.

```sh
lake exe cache get $(cat scripts/mathlib-modules.txt)
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the definitions, theorem types and
axioms. Each proof may use only `propext`, `Classical.choice` and
`Quot.sound`. Inspect the hypotheses in the theorem types as well.
See the [local verification record](audit/README.md) for the checked exports.
The pinned revisions are recorded in [lake-manifest.json](lake-manifest.json).

For the isolated comparison, run the [template script](scripts/verify-comparator.sh)
as an ordinary user in a clean Linux checkout with `bwrap`, Elan and
Python 3 installed. It uses the bundled comparator and independent kernels.

```sh
bash scripts/verify-comparator.sh
```

[formalization.yaml](formalization.yaml) records the mathematical sources,
earlier development, AI assistance, scope and review status. This project
uses the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate)
and the [Apache License 2.0](LICENSE).
