-- Prove2me | Theorems.hex_e0.hex_b4.Thm_CoherentZThreshold_theorem_1
-- name    : CoherentZThreshold.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:18.801074+00:00
-- url     : https://prove2.me/theorems/e0b47c34-a6c8-5297-9459-4aa8d9aebbb1
-- title:
--   Theorem 1: a positive coherent-error threshold $\delta_{\mathrm{th}}=1/(e[(e+1)c(r-1)+1])$ for CSS QLDPC families under ML Pauli recovery
-- statement:
--   Let $\{\mathcal Q_i\}$ be a family of CSS $(r,c)$-QLDPC codes with parameters $[[n_i,k_i,d_i]]$, $n_i\to\infty$, and let $d_{Z,i}$ be the minimum weight of a nontrivial logical Z operator (16). Assume a constant $k_0$ with $1\le k_i\le k_0$ for all $i$, $r\ge2$, $c\ge1$, and set $\Delta_0=c(r-1)$. For each $i$ the data qubits of $\mathcal Q_i$ undergo the coherent Z-rotation $U_{\theta_i}$ with $\theta_i\in(-\pi/4,\pi/4)^{n_i}$, followed by ideal syndrome measurement and maximum-likelihood Pauli recovery (any argmax decoder $\hat{\mathbf u}_i$, any admissible recovery vectors), and $F^{\mathrm{ML}}_{e,i}$ is the entanglement fidelity of the resulting logical channel. Suppose $\delta_*>0$ satisfies $\max_j|\tan2\theta_{i,j}|\le\delta_*$ for all $i$, and let $\delta_{\mathrm{th}}=1/(e[(e+1)\Delta_0+1])$. If $\delta_*<\delta_{\mathrm{th}}$, then with $b=\frac12\log(\delta_{\mathrm{th}}/\delta_*)$ and $C=(2^{k_0}-1)^2$, for all $i$,
--   $$1-F^{\mathrm{ML}}_{e,i}\le C\,n_i\,e^{-bd_{Z,i}}\le C\,n_i\,e^{-bd_i},$$
--   and, if $d_i/\log n_i\to\infty$, then $1-F^{\mathrm{ML}}_{e,i}\to0$ as $i\to\infty$.
--
--   Differences from the source:
--   - encoding: a CSS code of Sec. II B with fixed logical matrices $O_X,O_Z$ → `CSSCode n mX mZ k`, bundling $H_X,H_Z,O_X,O_Z$ with full row rank, $H_ZH_X^\top=0$, (5) and (7)–(9); reason: the standing assumptions of Sec. II B as structure fields; the same codes
--   - encoding: the recovery $R^f_s=Z(\mathbf e)$ for some $\mathbf e$ with $\mathbf eH_X^\top=\mathbf s$, $\mathbf eO_X^\top=f(\mathbf s)$ (53)–(54) → every function `e` with `IsRecoveryFor C f e`; reason: the paper notes that the action does not depend on the choice of $\mathbf e$; the Lean statement holds for every admissible choice
--   - encoding: $F_e$ (29) of the logical channel $\Lambda^f$ on $\mathcal Q\cong(\mathbb C^2)^{\otimes k}$ with Kraus operators $K^f_s=R^f_s\Pi_sU_\theta\Pi_{\mathcal Q}$ (71) → `entFidelity (logicalChannel C θ e)`: the real part of (29) for the channel with Kraus operators $V^\dagger K_sV$, $V|\alpha\rangle=|\bar\alpha\rangle_Z$; reason: $K_s$ maps $\mathcal Q$ into $\mathcal Q$, so these are the Kraus operators (71) written in the logical Z basis; (29) is a real number
--   - encoding: a family $\{\mathcal Q_i\}_{i\ge1}$ → a family indexed by $i\in\mathbb N$ (from $0$); reason: index shift; same families and limits
--   - encoding: a constant $k_0$ with $1\le k_i\le k_0$ (60) → `k0 : ℕ`; reason: the $k_i$ are integers: for a real $k_0$ the statement with $\lfloor k_0\rfloor$ gives a smaller constant $C$, so the two forms are equivalent
--   - encoding: the code distance $d=\min\{|L|:L\in\mathcal N(\mathcal S)\setminus(\mathcal S\cdot\mathcal Z)\}$ → `CSSCode.distance`: minimum of `pauliWt x z` over symplectic pairs $(x|z)$ with $H_Zx^\top=0$, $H_Xz^\top=0$, not both in the row spaces of $H_X$, $H_Z$; reason: Paulis up to phase are symplectic pairs; commuting with all generators is membership in $\mathcal N(\mathcal S)$; same minimum
--   - reading: $d_Z=\min\{\mathrm{wt}(\mathbf e):\mathbf eH_X^\top=0,\ \mathbf eO_X^\top\neq0\}$ (16), a minimum over a set nonempty only when $k\ge1$ → `CSSCode.dZ` (`sInf` in ℕ) with the hypothesis $1\le k$; reason: $d_Z$ is defined only for $k\ge1$; every code to which the paper applies the statement has $k\ge1$
--   - encoding: constants $r$, $c$ bounding the row and column weights of $H_X$, $H_Z$ → `r c : ℕ`; reason: row and column weights are integers, so a real bound $r$ (resp. $c$) is the same condition as $\lfloor r\rfloor$ (resp. $\lfloor c\rfloor$); every constant built from $r$, $c$ ($\Delta_0$, $\delta_{\mathrm{th}}$, $t^r$) is monotone in the direction that makes the natural-number statement imply the real one
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Theorem 1, p. 6

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Theorem 1** (pp. 6–7). Let `{Q_i}` be a family of CSS `(r, c)`-QLDPC codes `[[n_i, k_i, d_i]]`
with `n_i → ∞`, `1 ≤ k_i ≤ k_0` (60), `r ≥ 2`, `c ≥ 1`, `∆₀ = c(r − 1)`. Suppose the data qubits of
`Q_i` undergo the coherent Z-rotation (47) with angles `θ_i ∈ (−π/4, π/4)^{n_i}`, followed by ideal
syndrome measurement and maximum-likelihood Pauli recovery (58) (any argmax selection `û_i`, any
admissible recovery vectors), `F^ML_{e,i}` the entanglement fidelity of the logical channel, and
`max_j |tan(2θ_{i,j})| ≤ δ_*` (61) for all `i`. With `δ_th = 1/(e[(e+1)∆₀ + 1])` (62), if
`0 < δ_* < δ_th`, then with `b = ½ log(δ_th/δ_*)` (63) and `C = (2^{k_0} − 1)²` (64), for all `i`,
`1 − F^ML_{e,i} ≤ C n_i e^{−b d_{Z,i}} ≤ C n_i e^{−b d_i}` (65); in addition, if `d_i/log n_i → ∞`
then `1 − F^ML_{e,i} → 0`. -/
theorem theorem_1 (n mX mZ k : ℕ → ℕ) (C : ∀ i, CSSCode (n i) (mX i) (mZ i) (k i))
    (r c : ℕ) (hr : 2 ≤ r) (hc : 1 ≤ c) (hC : ∀ i, (C i).IsQLDPC r c)
    (hn : Tendsto n atTop atTop) (k0 : ℕ) (hk : ∀ i, 1 ≤ k i ∧ k i ≤ k0)
    (θ : ∀ i, Fin (n i) → ℝ) (hθ : ∀ i j, |θ i j| < Real.pi / 4)
    (δs : ℝ) (hδs : 0 < δs) (htan : ∀ i j, |Real.tan (2 * θ i j)| ≤ δs) (hδth : δs < deltaTh r c)
    (uhat : ∀ i, F2Vec (mX i) → F2Vec (k i)) (e : ∀ i, F2Vec (mX i) → F2Vec (n i))
    (hML : ∀ i, IsMLDecoder (C i) (θ i) (uhat i)) (he : ∀ i, IsRecoveryFor (C i) (uhat i) (e i)) :
    (∀ i, 1 - entFidelity (logicalChannel (C i) (θ i) (e i)) ≤
          ((2 : ℝ) ^ k0 - 1) ^ 2 * (n i : ℝ) * Real.exp (-(1 / 2 * Real.log (deltaTh r c / δs)) * ((C i).dZ : ℝ)) ∧
        ((2 : ℝ) ^ k0 - 1) ^ 2 * (n i : ℝ) * Real.exp (-(1 / 2 * Real.log (deltaTh r c / δs)) * ((C i).dZ : ℝ)) ≤
          ((2 : ℝ) ^ k0 - 1) ^ 2 * (n i : ℝ) * Real.exp (-(1 / 2 * Real.log (deltaTh r c / δs)) * ((C i).distance : ℝ))) ∧
    (Tendsto (fun i => ((C i).distance : ℝ) / Real.log (n i : ℝ)) atTop atTop →
      Tendsto (fun i => 1 - entFidelity (logicalChannel (C i) (θ i) (e i))) atTop (𝓝 0)) := by sorry

end CoherentZThreshold
