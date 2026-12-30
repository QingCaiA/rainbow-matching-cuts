# A change of order between the one-subdivisions of K6 minus an edge and K6

一重细分的彩虹配额阈值从缺边六点团的对数修正阶降至完整六点团的线性阶

Write S(F) for the graph obtained by subdividing each edge once with a distinct new vertex. For S(K5) and S(K6 minus one edge) the threshold has order (k^4/ln k)^(1/3), whereas for S(K6) it has order k. For a fixed finite loopless multigraph F, the absence of a vertex partition into an induced 2-degenerate graph and an induced forest suffices for S(F) to have threshold of order k. The report separates the formalized clique results from extensions that use written arguments.

The threshold is the least nonnegative integer N such that for every n ≥ N every labelled nonnegative integer k-vector summing to n choose two can be realized as exact edge-colour counts on the complete graph of order n while avoiding a non-induced copy with all its edges pairwise different in colour, including across components.

Research software and technical report. The verification notes specify the scope of formal proofs, finite checks and written arguments. AI systems assisted with research, drafting and review. This record makes no claim of priority or human peer review.

QingCaiA · [Previous version](https://zenodo.org/records/25140041)

For the definition of the threshold, see [Wu and Yan, Definition 1.3](https://arxiv.org/pdf/2309.05606#page=2).

Read the modules in order. The complete-clique question left open in Missing is resolved in Complete.

## 报告与复算

每个目录可单独阅读。进入对应目录后运行表中的命令。软件包保留各阶段的记号，后续章节更新的结论优先。

|专题|正文|核验范围|离线检查|
|---|---|---|---|
|匹配删环|[正文](Matching/数学证明.md)|[核验](Matching/验收.md)|`python -B -X utf8 复算.py`|
|五点团|[正文](Five/研究结论.md)|[核验](Five/验收.md)|`python -B -X utf8 复验.py`|
|缺边六点团|[正文](Missing/研究结论.md)|[核验](Missing/验收.md)|`python -B -X utf8 复验.py`|
|完整六点团|[正文](Complete/研究结论.md)|[核验](Complete/验收.md)|`python -B -X utf8 复验.py`|

表中命令复算有限数据或检查随附记录。完整 Lean 重编请按核验章节操作。原始报告内的验收次数指研究阶段。此版逐文件核对所附 Lean 源码，未重新执行全部内核重放。原始验收日志中的本机路径已作替换。涉及脚本默认值与日志路径变动时，PublicNormalization.json 给出变更前后的散列。内部审查对话不随包分发。

Upstream notices and licences are retained in their respective directories. See also the licence information in the associated Zenodo record.
