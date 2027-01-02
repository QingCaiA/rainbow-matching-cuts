# Rainbow thresholds for one-subdivisions

**[Lean supplement · Rainbow subdivisions: Lean proofs of mixed exclusions and a suffix colouring criterion](ExtensionProofs/README.md)**

缺边六点团一重细分的联合删禁与保留首份扩张。另证后缀染色的分割判据及最小宿主阶。

The one-subdivision of K6 minus one edge admits simultaneous vertex and colour exclusions under an explicit budget. A separate result extends a prescribed embedding at a suitable order. The suffix colouring criterion for loopless multigraphs is verified in both directions with minimum host size.

Lean supplement. AI systems assisted the research and verification. No claim of human peer review or priority is made.


[中文](README.zh-CN.md)

Write S(F) for the graph obtained by subdividing every edge of F once with a distinct new vertex. With exact edge-colour counts on a complete host, any fixed positive number of disjoint copies of S(K₆ − e) has the same threshold order as a single copy. All target edges must have distinct colours, including across copies.

| Study | Result and scope |
| --- | --- |
| [Clique boundary](CliqueBoundary/README.md) | S(K₅) and S(K₆ − e) have order $(k^4/\ln k)^{1/3}$, whereas S(K₆) has linear order. The report distinguishes Lean proofs from written extensions. |
| [Edge deletions and disjoint copies](RobustSubdivision/README.md) | For S(K₆ − e), the order for any fixed positive number of copies is $(k^4/\ln k)^{1/3}$. In a host range depending on the deletion budget, one quota vector per order forces a copy in every realization even after the allowed edges are removed. |
| [Decycling matchings](#base-results) | Structural tests for the graph classes covered by the original results. The classification does not cover arbitrary base graphs. |

<details>
<summary>Study notes, verification scope and version history</summary>

## [Rainbow forcing after edge deletions for the one-subdivision of K6 minus an edge](RobustSubdivision/README.md)

对缺一边六点团的一重细分，证明抗删边强迫与固定多份不交并的精确阈值阶。

A single exact colour distribution forces a rainbow copy even after an adversary removes any fixed multiple of the mean colour-class size, on a range of host orders depending on that multiple. The threshold for any fixed number of disjoint copies remains of order (k^4/log k)^(1/3). A two-scale estimate covers unions with books in the stated range.

Research software and technical report. AI systems assisted with research, drafting and review. No claim of priority or human peer review is made.

[Report, source and verification](RobustSubdivision/README.md) · [Previous revision](https://github.com/QingCaiA/rainbow-matching-cuts/tree/298dac5a6ea5a96634264af4d0c39bb45d24ada2)

## [A change of order between the one-subdivisions of K6 minus an edge and K6](CliqueBoundary/README.md)

一重细分的彩虹配额阈值从缺边六点团的对数修正阶降至完整六点团的线性阶

Write S(F) for the graph obtained by subdividing each edge once with a distinct new vertex. For S(K5) and S(K6 minus one edge) the threshold has order (k^4/ln k)^(1/3), whereas for S(K6) it has order k. For a fixed finite loopless multigraph F, the absence of a vertex partition into an induced 2-degenerate graph and an induced forest suffices for S(F) to have threshold of order k. The report separates the formalized clique results from extensions that use written arguments.

The threshold is the least nonnegative integer N such that for every n ≥ N every labelled nonnegative integer k-vector summing to n choose two can be realized as exact edge-colour counts on the complete graph of order n while avoiding a non-induced copy with all its edges pairwise different in colour, including across components.

Research software and technical report. The verification notes specify the scope of formal proofs, finite checks and written arguments. AI systems assisted with research, drafting and review. This record makes no claim of priority or human peer review.

[Report and source](CliqueBoundary/README.md) · [Previous snapshot](https://github.com/QingCaiA/rainbow-matching-cuts/tree/86b5c303d2b05559e2d15530eeb55a2fd7d2bd82)

</details>

## Base results

**Rainbow one-subdivisions and decycling matchings**

[中文概要](README.zh-CN.md) · [Paper and proofs in Chinese](PAPER.md) · [Proof map](CLAIMS.md) · [Prior art](PRIORITY.md) · [Verification](verification/check.txt)

**When does the prescribed-colour threshold of a one-subdivision drop below the four-thirds scale?** For three classes of cores a single finite test decides the question.

Let $F$ be a fixed finite loopless multigraph. Replace every edge by a path of length two with its own new internal vertex to obtain $S(F)$. Test the following condition on $F$.

> There is an independent set $K$ such that the edges remaining after deleting $K$ are the disjoint union of a forest and a matching.

Each edge has its own index, even when the two ends agree with those of another edge. The two edge sets may share vertices. Write $C(F)$ for the test.

For a graph $H$, [Wu and Yan, Definition 1.3 and Question 1.5](https://arxiv.org/pdf/2309.05606v1#page=2) ask for the smallest $N=g(H,k)$ such that every integer $n\ge N$ and every ordered vector of $k$ nonnegative integers summing to $\binom n2$ admit an edge-colouring of $K_n$ with those exact colour counts and no rainbow copy of $H$. Rainbow means that all the edges in one copy have distinct colours. Copies can be non-induced. If no starting order exists, the value is infinite.

## Results

For each of the following classes,

$$
 g(S(F),k)=o(k^{4/3})\quad\Longleftrightarrow\quad \neg C(F).
$$

* [Cores of vertex arboricity at most two](Rainbow/MatchOrders.lean#L53), using induced multigraph forests. This partition can be unrelated to $K$.
* [All simple cores with a universal vertex](Rainbow/Classes.lean#L100).
* [All simple cores on at most seven vertices](Rainbow/Classes.lean#L107).

If $C(F)$ holds in this range, every valid starting order exceeds $k^{4/3}/L_F$ for sufficiently large $k$. If some nonempty set of $v$ vertices supports at least $2v$ edges, we obtain the [two-sided classification](Rainbow/MatchOrders.lean#L63)

$$
 g(S(F),k)=\Theta_F(k^{4/3})\quad\Longleftrightarrow\quad C(F).
$$

The upper constant on this branch is 12289. The [upper bound when the test fails](Rainbow/UpperTests.lean) is $131k(k/\ln k)^{1/3}$ for sufficiently large $k$, with no restriction on the core. Both upper bounds are inherited and rechecked here.

The contribution on the forcing side is [resilient even to simultaneous damage](Rainbow/MatchOrders.lean#L16). For each fixed $j\ge0$ choose a positive integer $L$ depending on $F,j$. For every sufficiently large $k$, at $n=\lfloor k^{4/3}/L\rfloor$ there exist an integer $A\ge n$ and a realizable distribution of maximum entry at most $A$. Every realization still contains a rainbow $S(F)$ after forbidding up to $j$ vertices and $j$ colours and deleting up to $A$ undirected edges. See the exact [quantifiers](Rainbow/OrdersExtra.lean) and [survival predicate](Rainbow/Survive.lean).

## Two sharp distinctions

![The two graphs, their independent sets, their decycling matchings and their remaining forests](witnesses.svg)

The illustration shows the cores. Crossings without dots are not vertices. Colours encode the deletion certificates.

* **Six vertices.** Let $P_t$ be $t$ copies of $K_4$ sharing an edge and otherwise disjoint. After any independent set is deleted, at least $t$ further edge deletions are needed to leave a forest. A matching of exactly this size suffices. The left example $P_2$ is smallest among simple graphs distinguishing the test from a single extra edge. For every fixed $t\ge3$, the subdivision has order $\Theta_t(k^{4/3})$. For $P_2$ we assert the lower bound only. [Family](Rainbow/Petals.lean) · [Minimality](Rainbow/ManyEdges.lean) · [Five-vertex bound](Rainbow/Classes.lean#L114)
* **Eight vertices.** Join two independent vertices to two disjoint triangles. The right example passes the test but admits no partition into two induced forests. If the two hubs are on different sides, some triangle puts two vertices with one hub. If the hubs are together, each triangle contributes a vertex to that side, giving a four-cycle. The [witness](Rainbow/BoundaryEight.lean#L149) and the [seven-vertex lemma](Rainbow/Classes.lean#L62) prove minimality. The threshold of this example is left open.

## How one centre can certify many routes

The [earlier forcing theorem](https://github.com/QingCaiA/rainbow-forest-subdivisions/tree/a60553a2f1ffa507e20d0d59b7fab01b29cf9623) could reserve one centre to close one edge. A second use of the same middle vertex would break injectivity.

Fix two ends. A proper two-edge path through a centre is fragile if one can block every proper route by forbidding at most $h$ vertices and $h$ colours while keeping its two colours permitted. Its middle vertex may be forbidden. [At most $h+2h^2+2h^3$ centres are fragile](Rainbow/Reroute.lean#L79). First fix both colours, then just one, and finally neither. This count has a classical set-pair interpretation.

[Sum over endpoint pairs](Rainbow/PruneRisk.lean#L27) and discard centres with too many endpoints of high conflict degree. At a surviving centre discard the few exceptional endpoints. [Embed a labelled forest](Rainbow/Shielded.lean#L283) avoiding every conflicting pair while keeping all vertex labels and edge colours jointly distinct. Each label is the colour from the reserved centre. Every pair of distinct branch vertices can now change middle vertex, subject to protecting its two labels. [Route a matching one edge at a time](Rainbow/MatchExtend.lean#L14), reserving all labels except the current two. Disjointness of the matching keeps those two colours available until their turn. The two-forest assumption is used only in the other branch of the [finite forcing proof](Rainbow/MatchForce.lean#L21).

## Verification

Use Lean 4.19.0 as pinned in [lean-toolchain](lean-toolchain), Git and Python 3.10 or newer. With Elan, in a fresh checkout run

~~~sh
lake exe cache get
python verify.py
python experiments.py --seven
~~~

If the nine pinned dependency checkouts have already been built, the checker can use their cache directly.

~~~sh
python verify.py --packages /path/to/pinned/packages --record
~~~

The [verifier](verify.py) checks dependency revisions and tracked-file status, builds the project in an empty temporary directory with one Lean thread and warnings as errors, prints named statements and their axioms, and checks the transitive axiom union for all declarations. [Replay](Replay.lean) resubmits all project declarations to the kernel on a base containing only the external imports. It rejects project axioms and unsafe or partial declarations. The trust boundary includes the pinned Lean toolchain and prebuilt external imports.

The [recorded check](verification/check.txt) covers 104 modules and 425 public theorems and lemmas, including 65 in 15 added modules. There are 1,616 entries, four identical repeats and 1,612 distinct declarations. The axiom union consists of propext, Classical.choice and Quot.sound. The separate [finite experiments](verification/experiments.txt) supply no proof inputs. Omit --seven for a shorter run.

This manuscript leaves the unrestricted matching test, the exact order on the negative branch and the full degeneracy-two problem open. No claim of priority or external peer review is made.

QingCaiA · 13 December 2026 · With OpenAI Codex contributions to research, formalization, verification and writing. [MIT code](LICENSE) · [CC BY 4.0 paper and documentation, sources and credits](NOTICE.md)
