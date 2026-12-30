# Pairwise balanced designs and obstructions for Erdős #734

**[Erdős #734](https://www.erdosproblems.com/734) remains open.** This repository
proves an upper bound for all sufficiently large orders, a transfer theorem,
and necessary conditions for several proposed constructions. The gap between
the exponents $3/4$ and $1/2$ remains.

A proper pairwise balanced design on $n$ points is a family of blocks of sizes
$2,\ldots,n-1$ covering each unordered pair exactly once. Write $M$ for the
largest number of blocks of any one size. The question asks whether **one**
constant $C>0$ permits $M\le C\sqrt n$ for **every** sufficiently large $n$.
The design may depend on $n$.

[Full index of 397 Lean theorems](THEOREMS.md) · [Verification](#verification) ·
[Prior work](#prior-work)

## What is proved

### Constructions and transfer

* [`Design734.Affine.affine_upper`](constructions/Upper.lean) gives
  $M\le C\sqrt n\sqrt{\sqrt n}$ for all sufficiently large $n$.
  The proof chooses $C=2^{28}$ and thins an affine plane of prime order.
  This recovers the classical exponent with a nonoptimized constant.
* [`Design734.bounded_ratio_sufficient`](constructions/Ladder.lean) reduces
  #734 to finding good orders with bounded ratios. Fix $C>0$ and an integer
  $D\ge1$. Suppose that for each sufficiently large $m$ some
  $N\in[m,Dm]$ supports a proper design with $M\le C\sqrt N$.
  Then the requested upper bound holds at every sufficiently large order
  with a possibly larger constant. Existence on an arbitrary unbounded
  sequence leaves this interval hypothesis open.
* [`Design734.sufficient`](constructions/Design734.lean) and
  [`Design734.coarse_sufficient`](constructions/Coarse.lean) give two other
  sufficient conditions, using translated difference covers and bounds on
  counts in windows of block sizes. Neither existence hypothesis is proved.

### Trapped pairs and projections

A set is closed if it contains the whole block through each pair of its
points. A pair is trapped if, for every third point, a proper closed set
contains all three. The set may vary with the third point.

[`PBD734.trapped_power`](PBD734.lean#L559) proves that a single trapped pair
in a proper design of order $n\ge6^7$ forces
$$n^5\le(168M)^7.$$
Consequently, for each fixed square-root cap and all sufficiently large
orders, every pair extends to a generating triple (`eventual_generation`).
The finite argument bounds crossings of closed sets and counts trapped
third points outside the pair's block (`generation_bound`).

[`PBD734.Projection`](PBD734.lean#L665) requires a map into a master design
whose image contains distinct points and lies in no single master block.
Each source block must collapse to a point or map injectively into a master
block. A repeated image then traps a pair. This yields the same power bound
(`projection_power`) and eventual injectivity (`eventual_injective`).
These hypotheses restrict which blowups the argument excludes.

### Degree variance and Veblen tests

[`PBD734.point_count_le_blocks`](PBD734.lean#L1351) gives the de Bruijn–Erdős
bound for proper designs with $n>1$. For a subfamily of $f$ blocks let $I$
count incidences and $D$ count ordered disjoint block pairs. The degree
variance identity and `disjoint_discrepancy` control the difference between
$f(f-1)+I-I^2/n$ and $D$. For positive integers $r,t$ with $2r+tM\le f$,
`hereditary_sharp` gives $(rt)^2\le n(I-2r+D)$.

Take two intersecting blocks as axes. A cell joins one nonintersection
point on each axis. A Veblen test fails when the joins of two cells in
distinct rows and columns are disjoint. The `pasch_*` theorems identify
and bound these counts. Fix $C,\delta>0$. For every sufficiently large
design with $M\le C\sqrt n$ and each grid with at least $\delta\sqrt n$
points off the intersection on each axis, [`eventual_collisions`](PBD734.lean#L2324)
bounds the number of ordered cell pairs whose failure counts differ by at
most $\sqrt n$ by $D' n\sqrt n$ for a uniform $D'>0$.
`candidate_axes` supplies such a grid at $\delta=1/(4C)$ for proper candidates.
`collision_reduction` derives a weaker grid condition from #734. It gives
only the forward implication.

### Restricted geometric and algebraic models

* [`Design734.spread_obstruction`](constructions/Spread.lean) considers a
  proper design on at least two points supported by at most $r^2$ indexed
  sets, with positive constant point degree $r$ and pair degree at most one.
  For $w^2\ge2r$ it gives $n\le2(2w+1)M$. For example, lines restricted
  from a projective plane of order $q$ have $r=q+1$ when all line indices
  are retained. For a proper trace of density bounded below this gives
  $M=\Omega(n^{3/4})$. This specialization is a mathematical consequence
  of the abstract statement.
* [`Design734.Dense.obstruction`](constructions/Dense.lean) treats a trace
  inside a larger design under explicit block-count, density and window
  bounds. [`Dense.affine_obstruction` and `Coordinates.projected_obstruction`](constructions/AffineTrace.lean)
  require an affine trace or a field representation with a dense graph
  and small projections. No such representation is assumed for general #734.
* [`Design734.Layers.quadratic_obstruction`](constructions/Layers.lean)
  gives $|K|\le32M$ for a two-layer difference cover with an injective
  coordinate on at least nine points and at most $M$ domains of each size
  in each layer. Here $M$ counts domains. [`Many.quadratic_obstruction`](constructions/Many.lean)
  has an explicit avoidance bound as input. The asymptotic
  `Many.many_obstruction` assumes the four-letter density Hales–Jewett
  statement `DHJ4`.
* Further results concern [affine-linear heights](constructions/Rigid.lean),
  [group orbits](constructions/Group.lean), [twisted covers](constructions/Secants.lean)
  and [matched partitions](constructions/Profile.lean). See the
  [theorem index](THEOREMS.md) for all assumptions and auxiliary results.

## Verification

Run `./verify.sh` from a checkout on Linux with Bash, Git, Python 3.10+,
GNU coreutils and [Elan](https://github.com/leanprover/elan). The first run
needs network access and enough space for two Lean toolchains and Mathlib
caches. To verify one project, use `./verify.sh structural` or
`./verify.sh constructions`. Both commands include the finite checks.

| Project | Lean | Formal Conjectures | Mathlib |
| --- | --- | --- | --- |
| [Structural results](PBD734.lean) | 4.36.0 | [2512c45](https://github.com/google-deepmind/formal-conjectures/blob/2512c4587496855544953c73874432e58fa3ab6d/FormalConjectures/ErdosProblems/734.lean) | [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) |
| [Constructions and obstructions](constructions/) | 4.34.1 | [2b2948b](https://github.com/google-deepmind/formal-conjectures/blob/2b2948b71928c7ed08fd6f32622d83f8379fc77b/FormalConjectures/ErdosProblems/734.lean) | [d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) |

The two projects keep their original dependency pins. Both import
[the design predicate](https://github.com/google-deepmind/formal-conjectures/blob/2512c4587496855544953c73874432e58fa3ab6d/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean).
The verifier checks file hashes, builds the modules, replays the local
declarations with `leanchecker`, and checks the dependencies against each
Lake manifest. [The audit](checks/audit.py) checks identical source digests
for the problem and predicate at both pins. It extracts only the proposition
from the upstream declaration and asks Lean to accept it directly as the
premise of `collision_reduction` and the conclusion of the three sufficient
conditions. It never uses a proof of the open problem. For every indexed
theorem it prints the axiom dependencies and permits only `propext`,
`Classical.choice` and `Quot.sound`.

[Finite witnesses](checks/verify_734_witnesses.py) include designs of orders
25, 40, 49, 54, 75, 80 and 81, two partitions at order 625, and relative
difference family checks for selected primes through 103. The order-625
checks concern partitions only. [Generation](checks/generation.py) and
[grid](checks/grids.py) tests cover small designs and selected larger
examples. All three scripts use the Python standard library and include
negative controls. These computations give finite evidence only.

## Prior work

Erdős and Purdy stated the $O(n^{3/4})$ bound in
[Some Combinatorial Problems in the Plane, Theorem 2 (1978)](https://users.renyi.hu/~p_erdos/1978-42.pdf).
See also [Erdős (1981), p. 35](https://www.renyi.hu/~p_erdos/1981-16.pdf).
The [Erdős Problem a Day report](https://erdosproblemaday.com/report/734)
already describes the dense projective-plane obstruction, small exact
values and the difficulty of passing to arbitrary orders.
[Related necessary conditions](https://github.com/tunaovul/erdos734-purdy-necessary-lean)
bound the largest block and point degrees. See also
[translated layers and trace sampling](https://github.com/R0B0WARRI0R/erdos-734-trace),
[sloped quadratic families](https://github.com/llopez-s/erdos-734-sloped-designs)
and [weighted incidence bounds](https://github.com/llopez-s/erdos-734-incidence-bounds).
The [lower-bound contribution](https://github.com/google-deepmind/formal-conjectures/pull/10541)
concerns a different direction of the inequality. We claim no priority
for the classical bound or the projective-plane argument.

As of 30 December 2026, [Erdős Ledger](https://erdosledger.com/problems/734),
[Erdős Problems AI](https://erdosproblems.ai/problems/734) and
[Erdős Problem a Day](https://erdosproblemaday.com/problem/734) list the
full question as open. The [statement audit](https://github.com/BoltonBailey/formal-conjectures-ai-review/blob/main/audits/FormalConjectures/ErdosProblems/734/Erdos734-erdos_734.json)
assesses the formulation.

## Author and license

Nicolas Fernando Martini (<nmartini.dev@gmail.com>) · [Apache-2.0](LICENSE) ·
[Citation metadata](CITATION.cff)
