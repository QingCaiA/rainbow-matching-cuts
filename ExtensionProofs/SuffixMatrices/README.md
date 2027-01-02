# When does a suffix colouring contain a rainbow one-subdivision?

QingCaiA · Lean 4 formalization supplement

The [previous archive](https://doi.org/10.5281/zenodo.25796443) proved necessity of a partition condition in Lean. Section 3 of the [earlier paper](https://github.com/QingCaiA/rainbow-matching-cuts/blob/af51102aef0527d546ed04942d9a32c880022a73/CliqueBoundary/Complete/补路障碍与分割的反向构造.md) gave the converse on paper. This supplement verifies the converse in the original matrix model and derives the minimum host order.

## Criterion

Take a finite loopless multigraph $F$ with vertex set $W$ and indexed edge set $E$. Every edge receives its own new midpoint, including parallel edges. The two halves of every edge must participate in a single globally rainbow copy.

Some suffix colouring contains a rainbow one-subdivision of $F$ **if and only if** the vertices of $F$ can be partitioned into two sets inducing a 2-degenerate multigraph and a forest. In the first part every nonempty induced subgraph must have a vertex of degree at most two. In the second the corresponding bound is one. Parallel edges count separately.

When the condition holds, the minimum possible host order is exactly $|W|+|E|$. Injectivity gives the lower bound. The construction attains it using just the original vertices and one private midpoint for every indexed edge.

The host, palette and colour counts are free to vary. The theorem concerns occurrence in this particular family of colourings. It does not give a forcing threshold for an arbitrary prescribed quota vector.

## Proof guide

* [Peeling](Lean/Peeling.lean) constructs an order by repeatedly removing a low-degree vertex in one part.
* [RankMap](Lean/RankMap.lean) turns the order into consecutive indices on the two sides and a monotone sequence of cut positions.
* [Realizable](Lean/Realizable.lean) places the midpoints and verifies that distinct edge halves have distinct colours in the actual matrix.
* [Minimum](Lean/Minimum.lean) combines this construction with the earlier necessary condition. The final declarations are **fits** and **least_size** in Rainbow.Stairs.Converse.

## Reproduction

Use Python 3.10 or newer, Lean 4.19.0 and [Mathlib c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). Keep the [earlier Lean directory](https://github.com/QingCaiA/rainbow-matching-cuts/tree/af51102aef0527d546ed04942d9a32c880022a73/CliqueBoundary/Complete/Lean) with its Rainbow subdirectory. From this supplement, with Lean managed by Elan, run

~~~text
lake update
lake exe cache get
lake env python -B -X utf8 check.py --base /path/to/CliqueBoundary/Complete/Lean
~~~

The last command also works in an existing Lake environment for the same dependencies, using the absolute path of [check.py](check.py). The checker compares sources with [inputs.json](inputs.json), normalizing CRLF to LF. It rebuilds all project sources serially by default. With **--objects** followed by the root of a trusted build containing the earlier Rainbow objects, only the four new modules are recompiled. [Kernel replay](Replay.lean) checks the entire imported project in either mode.

The recorded run used prebuilt Mathlib and 56 earlier project modules with verified source and object hashes. The four new modules were recompiled. Replay checked 1,081 distinct declarations across 60 modules, including 856 theorem declarations with auxiliaries. Only propext, Classical.choice and Quot.sound occurred as transitive axioms.

AI assisted the proofs and verification. No independent human peer review or priority claim is implied.
