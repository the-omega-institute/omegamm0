# 在 MM0 上运行 OmegaMath

[English](README.md) · [图解规格、证明、内核与编译器](spec/OVERVIEW.zh-CN.md) · [第一阶段路线图](https://github.com/the-omega-institute/omegamm0/issues/1) · [需求目录](spec/catalog.json)

本仓移植二进制运算、首匹配 FRACTRAN 和有理格点对称。[审阅草案](spec/omega_core.mm0.draft) 有零条公理和 18 条带前提的转换定理。[MM1](omega_core.mm1) 提供证明。正式规格由持有人管理，当前草案未经签署。

## 三仓协作

[Chrono Harness 升级](https://github.com/the-omega-institute/omegamm0/issues/23)仅涉及三个仓库。
[omegammX](https://github.com/the-omega-institute/omegammX) 提供科研包并重放计算结果，
[omegalang](https://github.com/the-omega-institute/omegalang) 将同一份源码编译为 Rust 和证明证书，
本仓 [omegamm0](https://github.com/the-omega-institute/omegamm0) 独立核验证书。各仓分别固定工具版本并运行自己的检查。

## 零公理验证器候选

见 [v2 路线图](https://github.com/the-omega-institute/omegamm0/issues/8)、
[架构与验收](spec/ARCHITECTURE.md) 和 [计算契约](spec/GENESIS_CONTRACT.md)。
[创世候选规格](spec/genesis.mm0) 共 0 条公理。每个定理都显式接受一个假设。
`add_sound` 只证明一次定义转换，无法从名字或转换推出一般正确性。
内核只由人类合并与冻结。原先的 18 条转换继续使用自己的草案。

## 生成与复核

在 Linux 仓库根目录执行 `sh verify.sh`。需要 sh、curl、tar、coreutils、GCC、支持 2024 edition 的 Rust 和 Cargo，以及访问 GitHub 和 crates.io 的网络。脚本核对源码归档的 SHA-256，按 Cargo 锁文件构建工具。MM1 编译有警告就失败。C 内核通过后才替换根目录的 `omega_core.mmb`。命令失败时，旧证书不能作为本次通过的证据。CI 将证书和草案保存在共享的 `chrono-unit-rust-proof-policy` 归档中，保留一天。

复核现有证书可运行 `sh verify.sh --verify-only`，只构建 C 校验器。已安装校验器时可以离线执行 `mm0-c omega_core.mmb < spec/omega_core.mm0.draft`。请独立保存认可的规格版本。校验成功不能证明谁签署了规格。

[构建入口](verify.sh) 固定使用[组织维护分支](https://github.com/the-omega-institute/mm0/tree/omega)的具体提交。编译器包含[阻止错误输入导出](https://github.com/digama0/mm0/pull/218)和[复用展开参数](https://github.com/digama0/mm0/pull/219)两项修复。C 校验器与[上游 0d414c0](https://github.com/digama0/mm0/tree/0d414c0bfdaaeb7fea571895127abc1fa5a3d956/mm0-c)一致。待上游合入两项修复、两个复现样例和本仓证书均通过后，可切回上游版本。

## 如何读证明

依据 [MM0 推理规则](https://github.com/digama0/mm0/blob/0d414c0bfdaaeb7fea571895127abc1fa5a3d956/mm0.md#verification)，没有公理也没有假设时，无法导出第一条无前提命题。每条定理以预期观测为假设，要求展开计算表达式后得到相同观测。只改一边的结果，转换就会失败。所有命题都不可证的解释仍然成立。人需要核对表达式对应的输入和数学含义。

**算术共六条。** 最外层是最低位。`b0 n` 表示两倍，`b1 n` 表示两倍加一。`a110` 表示两个输入位都是 1，进入该位的进位为 0。它写出 0 并选取带进位的高位分支。未选分支填入 `dead`。加减各有八种情况。判断 x ≤ y 时计算 y − x，末端出现 `deficit` 表示不足。MM1 的 `arithmetic` 宏在工具资源限制内按常量逐位构造证明。审阅时要核对位名和相邻进位。样例包含零、5 + 3、8 − 1、相等、不足和 (2^100 − 1) + 1。

**FRACTRAN 共一条。** 对照 [OmegaMath 的 Step](https://github.com/the-omega-institute/omegamath/blob/2fa25f5ccbfbe3297bab86362421975c0f83e365/src/OmegaMath/Computability/Fractran.lean)，解释器先查存储的分母。分量不足时记录槽位，继续检查下一条。首次命中时，状态减去分母指数再加分子指数，然后从程序头重新开始。三个槽位对应 2、3、5 的指数，各为 0 到 15。程序依次为 5/2、5/3。初态 [4,6,0] 同时满足两条，首步应为 [3,6,1]。前四步用第一条，后六步用第二条，最后在 [0,0,10] 验证两次失败并停机。规格固定这条轨迹和逐位操作。证书不含对任意程序的确定性或素因子分解定理。

**几何共十一条。** 沿用 [OctantEdgeSum](https://github.com/the-omega-institute/omegamath/blob/2fa25f5ccbfbe3297bab86362421975c0f83e365/src/OmegaMath/Geometry/OctantEdgeSum.lean) 的坐标镜像思路。这里扩展为三个带符号二进制分子，共用固定正分母 d。将大写 X 取为小写 x 的相反数，其他坐标同理。相邻交换重排六种轴序，三个反射重排八组符号。任意置换能分解为相邻交换，任意符号选择能由反射得到。最后六条核对六个单位位移在全部 48 个变换下的像。最近邻图中每条边长 1/d，最小正路径长度也是 1/d。从生成元推得闭合以及从边长推得图距离的论证在证书外。连续球面的测地线不在此模型内。

维护者可从[宿主指南](.chrono-harness/USAGE.md)和[文件登记](.chrono-harness/FILEMAP.json)查找本地与 CI 入口。
