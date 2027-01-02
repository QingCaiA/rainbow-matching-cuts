# Mixed exclusions and extension of a prescribed rainbow embedding

QingCaiA · Lean 4 formalization supplement

The [previous archive](https://doi.org/10.5281/zenodo.25858650) dealt with the one-subdivision $A$ of $K_6$ with one edge removed before subdivision. Its [proof](https://github.com/QingCaiA/rainbow-matching-cuts/blob/af51102aef0527d546ed04942d9a32c880022a73/RobustSubdivision/证明.md) explained on paper how to convert an edge budget into a growing vertex budget, including an example with 400 forbidden colours. This supplement formalizes the conversion with an explicit joint inequality and proves that a prescribed embedding can be retained pointwise when adding book components.

## Exclusions after seeing the colouring

A quota vector prescribes the count of each of $k$ labelled colours on the edges of $K_n$. Its entries are nonnegative integers totalling $\binom n2$. Copies are injective and need not be induced. All specified edges must receive distinct colours, including edges in different components.

Write $R=(k^4/\ln k)^{1/3}$. For every fixed integer $s\ge0$ there is an integer $J>0$ such that for all sufficiently large $k$, the interval $2k\le n\le\lfloor R/J\rfloor$ is nonempty. For **every** $n$ in that interval there is one realizable quota vector with each entry at most $\lfloor n^2/k\rfloor+1$. In **every** realization and for every forbidden vertex set $U$ and forbidden colour set $F$ satisfying

$$
|U|nk+|F|(n^2+k)\le3sn^2,
$$

there is a rainbow $A$ avoiding both. Thus one can exclude up to $\lfloor sn/k\rfloor$ vertices and $s$ colours simultaneously. The quota vector is chosen before the realization and exclusions. The embedding may depend on both.

[Growing.lean](Lean/Growing.lean) proves the joint statement in **mix_interval** and the rectangular budget in **growing**. Its key step bounds the number of spoiled edges by charging all edges at excluded vertices and all edges of excluded colours. The argument uses the earlier resilience theorem on the actual host.

## Extending the first embedding

Fix positive integers $m,t$. Let $G=mA$ and let $B_t$ consist of $t$ triangles sharing an edge, with distinct third vertices. For $r\ge1$ put $T=\min(R,\sqrt{k^3/r})$. Write $N$ for the least host order from which every subsequent order and every quota vector admit a realization avoiding a rainbow $G\sqcup rB_t$.

[AllBooks.lean](Lean/AllBooks.lean), **subdivision**, gives integers $J,K$ with $J>0$ and $(2J)^2\le K$. Whenever $k\ge K$ and $r(2J)^2\le k$, some $n\ge2k$ satisfies

$$
T/J<n+1\le N\le131T .
$$

At that $n$, there is a realizable vector such that every realization contains a rainbow $G$. Every given rainbow embedding of $G$ extends to the union with the $r$ books, **keeping each first-component vertex fixed**. The extension is in the same colouring. This conclusion concerns the constructed order and quota vector. It does not assert the extension property for every order or every vector.

[Transfer.lean](Lean/Transfer.lean) supplies the bounds-to-regularity and last-failure arguments. The general **all_pages** theorem requires single-target bounds. The specialization above discharges them using the earlier subdivision result.

## Reproduction

Use Python 3.10 or newer, Lean 4.19.0 and [Mathlib c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). Keep a copy of the [earlier Lean directory](https://github.com/QingCaiA/rainbow-matching-cuts/tree/af51102aef0527d546ed04942d9a32c880022a73/RobustSubdivision/Lean) with its Rainbow subdirectory. From this supplement, with Lean managed by Elan, run

~~~text
lake update
lake exe cache get
lake env python -B -X utf8 check.py --base /path/to/RobustSubdivision/Lean
~~~

The last command suffices from an existing Lake project with the same dependencies built, using the absolute path of [check.py](check.py). The checker compares sources with [inputs.json](inputs.json), normalizing CRLF to LF. By default it builds each source serially in a fresh temporary directory. The optional argument **--objects** takes the root of a trusted build containing the earlier Rainbow object files. In that mode only the supplement is recompiled. [Kernel replay](Replay.lean) covers the entire imported project in either mode.

The recorded check used prebuilt Mathlib and 158 earlier project modules with verified source and object hashes. The three new modules were recompiled. Replay checked 2,729 distinct declarations across 161 modules, including 2,140 theorem declarations with auxiliaries. Only propext, Classical.choice and Quot.sound occurred as transitive axioms.

AI assisted the proofs and verification. This formalization supplement makes no claim of independent human peer review or research priority.
