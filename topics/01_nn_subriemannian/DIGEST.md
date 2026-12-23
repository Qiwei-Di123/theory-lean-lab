# 课题 01 白话审计日报：神经网络的次黎曼几何与和乐漂移

> 本文件专门给人类阅读（同步推送至 Google Drive / 手机 `AI Hub` App）。每当云端或本地完成一轮 Lean 4 验真，独立审阅官都会把“它到底证了什么、有没有偷换条件、用 2×2 小例子怎么理解”写成白话卡片追加在下面。

---

## 当前总进度表

| 编号 | 命题简述 | 状态 | 审阅一致性 | 对应 Lean 文件 |
| :--- | :--- | :--- | :--- | :--- |
| **C01** | $W_2 W_1$ 梯度流下不平衡度 $C = W_1 W_1^\top - W_2^\top W_2$ 守恒 | 🟢 已验真 | `MATCHES` | `C01MatrixFactorization.lean` |
| **C02** | $W_2 W_1$ 精确 Lyapunov 方程与平衡态 $O(r)$ 规范对称三分法 | ⚪ 待验证 | - | - |
| **C03** | RMSNorm / 0-齐次径向纤维定理（连续流无法改变权重范数） | ⚪ 待验证 | - | - |
| **C04** | Prop 1：函数空间封闭性 $\iff S_\theta^+ \equiv 0$ | ⚪ 待验证 | - | - |
| **C05** | Prop 2：水平曲率与二阶特征学习 $\langle S^+, S^- \rangle \neq 0$ | ⚪ 待验证 | - | - |
| **C06** | Prop 3：Mirror Descent 静态势函数存在性障碍 | ⚪ 待验证 | - | - |

---

## 3 分钟看懂这个框架在说什么（启动导读）

- **一句话直觉**：训练神经网络时，我们表面上在调几亿个参数 $\theta$，但真正关心的是它表示的函数 $f = \Phi(\theta)$。很多不同的参数 $\theta$ 可以表示**完全相同的函数**（这叫“垂直纤维” $V_\theta$）；而梯度下降只沿着“能让函数变方向”的那些方向走（这叫“水平方向” $H_\theta$）。
- **核心问题**：如果只走水平方向（梯度下降），走一圈回到同一个函数 $f$ 时，**内部参数 $\theta$ 会不会悄悄漂移到一个“更聪明/特征更好”的新位置？**
  - 会漂移 → 几何上叫**和乐（Holonomy）**，在深度学习里就是**特征学习（Feature Learning）**！
  - 怎么精确刻画它？靠一个二阶张量 $S_\theta = S_\theta^+ + S_\theta^-$。
- **为什么一定要上 Lean 4？**：这些推导里充满转置、符号、正交投影和隐藏满秩假设，人眼看极容易被 AI 糊弄。接下来系统会按 **C01 → C06** 的顺序，一条一条用 Lean 4 真编译锁死，哪条有坑就当场抓出来！

---

## 2026-12-23 · C01 验真卡片：$W_2 W_1$ 梯度流的不平衡度守恒

- **状态**：`🟢 VERIFIED` ｜ **审阅一致性**：`MATCHES`（零缩水，且额外锁死了伴随算子与真微积分导数）
- **Lean 文件**：`TheoryLab/NNSubRiemannian/C01MatrixFactorization.lean`（commit `843dede`，CI run `51454022342`）

### 一句话白话
在两层线性网络 $\Phi(W_1, W_2) = W_2 W_1$ 里，只要按连续时间梯度流训练（不管损失函数怎么变、也不管有没有满秩），第一层和上一层“能量差”矩阵 $C = W_1 W_1^\top - W_2^\top W_2$ 的导数**永远精确为 0**——初始有多平衡（或不平衡），整个训练过程就一直锁定在那个状态。

### 成立前提（以及被 Lean 显式写死的条件）
1. **任意有限维度、任意矩阵**：$W_1 \in \mathbb{R}^{r\times d_{\text{in}}}$、$W_2 \in \mathbb{R}^{d_{\text{out}}\times r}$、$U \in \mathbb{R}^{d_{\text{out}}\times d_{\text{in}}}$；**不需要**方阵、**不需要**满秩、**不需要**可逆，代数恒等式甚至对任意交换环 $R$ 都成立。
2. **标准 Frobenius 度量 & 两层同学习率**：Lean 用 `realize_adjoint` 锁死了 $(\dot W_1, \dot W_2) = (W_2^\top U, U W_1^\top)$ 正好是 $D\Phi^*$ 在 $\langle A, B\rangle_F = \operatorname{tr}(A^\top B)$ 下的伴随。如果两层学习率不同（$\eta_1 \neq \eta_2$）、用了 Adam 预处理、或加了权重衰减，这个守恒就会被打破。
3. **连续时间 & 轨迹可微**：`hasDerivAt_imbalance_entry_eq_zero` 要求该时刻 $W_1(t), W_2(t)$ 逐元素可微且满足 ODE（对 $U(t)$ **不要求**连续或常值）；全局守恒 `imbalance_const_of_horizFlow_open` 只需开连通区间 $s \subseteq \mathbb{R}$（允许有限时间爆破），`imbalance_const_of_horizFlow` 覆盖全 $\mathbb{R}$。离散 SGD 步长 $\eta$ 会带来 $O(\eta^2)$ 漂移。
4. **未包含项**：Lean 没有证明 ODE 解的存在唯一性（命题本身谈的是“沿着满足方程的切向量/轨迹”）。

### 极简具体例子
- **$1\times 1$ 标量直觉**：$\Phi(w_1, w_2) = w_2 w_1$，$\dot w_1 = w_2 u, \dot w_2 = w_1 u$，则 $\frac{d}{dt}(w_1^2 - w_2^2) = 2w_1(w_2 u) - 2w_2(w_1 u) = 0$。训练轨迹被死死锁在双曲线 $w_1^2 - w_2^2 = c$ 上。
- **$2\times 2$ 非平衡、非对角矩阵验算**：取
  $$W_1 = \begin{pmatrix}2 & 0 \\ 0 & 1\end{pmatrix}, \quad W_2 = \begin{pmatrix}1 & 0 \\ 0 & 1\end{pmatrix}, \quad U = \begin{pmatrix}0 & 1 \\ -1 & 0\end{pmatrix}.$$
  初始不平衡度 $C = W_1 W_1^\top - W_2^\top W_2 = \begin{pmatrix}3 & 0 \\ 0 & 0\end{pmatrix} \neq cI_2$。
  算梯度速度：
  $$\dot W_1 = W_2^\top U = \begin{pmatrix}0 & 1 \\ -1 & 0\end{pmatrix}, \qquad \dot W_2 = U W_1^\top = \begin{pmatrix}0 & 1 \\ -2 & 0\end{pmatrix}.$$
  分别算两项变化率（注意每一项**自己都不是 0**！）：
  $$\frac{d}{dt}(W_1 W_1^\top) = \dot W_1 W_1^\top + W_1 \dot W_1^\top = \begin{pmatrix}0 & 1 \\ -2 & 0\end{pmatrix} + \begin{pmatrix}0 & -2 \\ 1 & 0\end{pmatrix} = \begin{pmatrix}0 & -1 \\ -1 & 0\end{pmatrix},$$
  $$\frac{d}{dt}(W_2^\top W_2) = \dot W_2^\top W_2 + W_2^\top \dot W_2 = \begin{pmatrix}0 & -2 \\ 1 & 0\end{pmatrix} + \begin{pmatrix}0 & 1 \\ -2 & 0\end{pmatrix} = \begin{pmatrix}0 & -1 \\ -1 & 0\end{pmatrix}.$$
  相减：$\dot C = \begin{pmatrix}0 & -1 \\ -1 & 0\end{pmatrix} - \begin{pmatrix}0 & -1 \\ -1 & 0\end{pmatrix} = 0$。精确抵消的核心原因就是 $\dot W_1 W_1^\top = W_2^\top U W_1^\top = W_2^\top \dot W_2$。

### 审阅结论（防作弊审计）
- **锁死了什么**（8 条定理全部 0 `sorry`）：
  1. `imbalance_transpose`：$C$ 恒对称；
  2. `realize_adjoint`：$(W_2^\top U, U W_1^\top)$ 确实是 $D\Phi^*$；
  3. `imbalance_tangent_deriv_eq_zero`：任意交换环与任意有限维度的纯代数抵消；
  4. `hasDerivAt_realize_entry`：`dRealize` 确实是 $W_2(t) W_1(t)$ 的真导数；
  5. `hasDerivAt_imbalance_entry_eq_zero`：任意时变 $U(t)$ 下的逐点真导数 $\dot C = 0$；
  6. `imbalance_const_of_horizFlow_open` / `imbalance_const_of_horizFlow`：任意开连通区间与全 $\mathbb{R}$ 上的守恒律 $C(t_1) = C(t_2)$；
  7. `balanced_preserved_of_horizFlow`：平衡初始化 $C(0) = cI_r$ 永久保持。
- **Kernel 公理核查**：`lake build` 完成 2002 个任务；`check_integrity.py` 通过（2 个文件，0 `sorry`，0 自定义公理）；`#print axioms` 显示全部定理仅依赖 Lean 标准公理 `[propext, Classical.choice, Quot.sound]`（`imbalance_transpose` 甚至不用 `Classical.choice`）。
- **与原推导有无缩水**：**无缩水**（`MATCHES`）。反倒补齐了“为什么 $(W_2^\top U, U W_1^\top)$ 真的是梯度方向”以及“真微积分 + 开区间守恒”两层严格性，为下一轮 **C02**（Lyapunov 方程与 $O(r)$ 规范对称三分法）打牢底座。
- **运行环境说明**：云端 VM 出网 DNS 无法解析 `raw.githubusercontent.com` 与 `release-assets.githubusercontent.com`，无法直接在 VM 内执行 `scripts/setup_lean.sh`；本轮通过在 `auto-explore` 新增 `.github/workflows/lean-verify.yml`，在 GitHub Actions `ubuntu-latest` 上真实跑通了 `scripts/setup_lean.sh` → `lake build` → `check_integrity.py` → `#print axioms`，并将完整输出回写至 commit comment 复核。
