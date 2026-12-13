# 许可、来源与贡献

QingCaiA，2026 年 12 月 13 日。《一重彩虹细分的匹配删环判据》。研究稿，未经独立同行评议。OpenAI Codex 参与了推导、反例搜索、Lean 程序与证明、实验、核验、查新和写作。发布账号负责选题与公开范围。作者署名和内核验证不构成数学优先权证明。

- 代码、构建文件和脚本采用 [MIT](LICENSE)，保留原版权声明。
- 论文、图示、说明、查新和对应表采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)（[法律文本](https://creativecommons.org/licenses/by/4.0/legalcode)）。再使用时应署名、给出许可链接并说明修改。
- 本库包含完整的项目证明源码。外部依赖按各自许可证使用，未随库分发其二进制文件。

## 直接来源

[QingCaiA/rainbow-forest-subdivisions，a60553a2f1ffa507e20d0d59b7fab01b29cf9623](https://github.com/QingCaiA/rainbow-forest-subdivisions/tree/a60553a2f1ffa507e20d0d59b7fab01b29cf9623) 的 Rainbow 目录中 88 个 Lean 文件逐字节保留。沿用该版 LICENSE、工具链、Lake 配置与锁文件、Git 忽略及行尾设置、verify.py 和 Replay.lean。Rainbow.lean 改为引入本次结论和原非平衡切口反例。Audit.lean 保留全声明遍历并加入新的打印与公理检查。新增文件清单见[证明对应表](CLAIMS.md)。

Shielded 和 SafeGrove 改写 Spokes 的逐层生长与森林编码。MatchExtend 改写 Extend 的保留旧路径归纳。MatchHub 复用 Combine 的粘合方式，改为从原候选域中重新选择各个中点。MatchForce 与 MatchOrders 在 Survive、OrdersExtra 的删损和取整步骤中换入新参数。CoreSplit、Feedback、Classes 使用并改写 Capacity、Pruning、Change 的度数与剥叶论证。BoundaryEight 使用 Examples 对三角形的已有编号。论文中对原有二择一、配额构造和上界的重述依据[前稿](https://github.com/QingCaiA/rainbow-forest-subdivisions/blob/a60553a2f1ffa507e20d0d59b7fab01b29cf9623/PAPER.md)，同为 QingCaiA 的 CC BY 4.0 作品。此处重组了叙述，另给出多条路径、分界例与结构定理的证明。

## 更早代码及外部包

前版的[来源清单](https://github.com/QingCaiA/rainbow-forest-subdivisions/blob/a60553a2f1ffa507e20d0d59b7fab01b29cf9623/NOTICE.md)列出 [rainbow-rectangle-forcing，fb01d80](https://github.com/QingCaiA/rainbow-rectangle-forcing/tree/fb01d80b9f96a39d7b8598a333d893428f4b7fbe) 的 53 个模块和 [rainbow-clique-subdivisions，eb2b867](https://github.com/QingCaiA/rainbow-clique-subdivisions/tree/eb2b867ae4748f3f492f00cb0a43c9bb68e7aee9) 的 16 个模块及其修改。较早的短路径、配额、三角链等代码均沿用相同的 MIT 许可和 QingCaiA 版权声明。

[Lean 4.19.0](https://github.com/leanprover/lean4/tree/v4.19.0)、mathlib、plausible、LeanSearchClient、importGraph、proofwidgets、aesop、Qq、batteries 采用 Apache-2.0，Cli 采用 MIT。具体版本和源码地址见 [lake-manifest.json](lake-manifest.json) 与 [lean-toolchain](lean-toolchain)。其许可文本保留在各自分发包中。
