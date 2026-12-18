-- Prove2me | Theorems.hex_fb.hex_19.Thm_CoherentZThreshold_eq_69
-- name    : CoherentZThreshold.eq_69
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:05.016046+00:00
-- url     : https://prove2.me/theorems/fb197c3d-6f31-5d67-b7ea-35bcb2f8f078
-- title:
--   Eq. (69): $1-F^{\mathrm{ML}}_{e,i}\to0$ whenever $bd_{Z,i}-\log n_i-2\log(2^{k_i}-1)\to\infty$
-- statement:
--   Consider a family of CSS $(r,c)$-QLDPC codes with $k_i\ge1$ (no bound $k_0$), $r\ge2$, $c\ge1$, angles $\theta_i\in(-\pi/4,\pi/4)^{n_i}$ with $\max_j|\tan2\theta_{i,j}|\le\delta_*$ for all $i$, $0<\delta_*<\delta_{\mathrm{th}}$, ideal syndrome measurement and maximum-likelihood Pauli recovery. With $b=\frac12\log(\delta_{\mathrm{th}}/\delta_*)$: if $bd_{Z,i}-\log n_i-2\log(2^{k_i}-1)\to\infty$, then $1-F^{\mathrm{ML}}_{e,i}\to0$.
--
--   Differences from the source:
--   - encoding: a CSS code of Sec. II B with fixed logical matrices $O_X,O_Z$ → `CSSCode n mX mZ k`, bundling $H_X,H_Z,O_X,O_Z$ with full row rank, $H_ZH_X^\top=0$, (5) and (7)–(9); reason: the standing assumptions of Sec. II B as structure fields; the same codes
--   - encoding: the recovery $R^f_s=Z(\mathbf e)$ for some $\mathbf e$ with $\mathbf eH_X^\top=\mathbf s$, $\mathbf eO_X^\top=f(\mathbf s)$ (53)–(54) → every function `e` with `IsRecoveryFor C f e`; reason: the paper notes that the action does not depend on the choice of $\mathbf e$; the Lean statement holds for every admissible choice
--   - encoding: $F_e$ (29) of the logical channel $\Lambda^f$ on $\mathcal Q\cong(\mathbb C^2)^{\otimes k}$ with Kraus operators $K^f_s=R^f_s\Pi_sU_\theta\Pi_{\mathcal Q}$ (71) → `entFidelity (logicalChannel C θ e)`: the real part of (29) for the channel with Kraus operators $V^\dagger K_sV$, $V|\alpha\rangle=|\bar\alpha\rangle_Z$; reason: $K_s$ maps $\mathcal Q$ into $\mathcal Q$, so these are the Kraus operators (71) written in the logical Z basis; (29) is a real number
--   - encoding: a family $\{\mathcal Q_i\}_{i\ge1}$ → a family indexed by $i\in\mathbb N$ (from $0$); reason: index shift; same families and limits
--   - reading: $d_Z=\min\{\mathrm{wt}(\mathbf e):\mathbf eH_X^\top=0,\ \mathbf eO_X^\top\neq0\}$ (16), a minimum over a set nonempty only when $k\ge1$ → `CSSCode.dZ` (`sInf` in ℕ) with the hypothesis $1\le k$; reason: $d_Z$ is defined only for $k\ge1$; every code to which the paper applies the statement has $k\ge1$
--   - generalization: a family as in Theorem 1 (including $n_i\to\infty$) without $k_i\le k_0$ → no hypothesis $n_i\to\infty$; reason: the implication follows from (68) for each code alone; families with $n_i\to\infty$ are a special case
--   - encoding: constants $r$, $c$ bounding the row and column weights of $H_X$, $H_Z$ → `r c : ℕ`; reason: row and column weights are integers, so a real bound $r$ (resp. $c$) is the same condition as $\lfloor r\rfloor$ (resp. $\lfloor c\rfloor$); every constant built from $r$, $c$ ($\Delta_0$, $\delta_{\mathrm{th}}$, $t^r$) is monotone in the direction that makes the natural-number statement imply the real one
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Eq. (69), p. 7

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Eq. (69)** (p. 7). For a family of CSS `(r, c)`-QLDPC codes with `k_i ≥ 1` (no upper bound
`k_0`) under the hypotheses of Theorem 1, `1 − F^ML_{e,i} → 0` whenever
`b d_{Z,i} − log n_i − 2 log(2^{k_i} − 1) → ∞`, with `b = ½ log(δ_th/δ_*)`. -/
theorem eq_69 (n mX mZ k : ℕ → ℕ) (C : ∀ i, CSSCode (n i) (mX i) (mZ i) (k i))
    (r c : ℕ) (hr : 2 ≤ r) (hc : 1 ≤ c) (hC : ∀ i, (C i).IsQLDPC r c)
    (hk : ∀ i, 1 ≤ k i)
    (θ : ∀ i, Fin (n i) → ℝ) (hθ : ∀ i j, |θ i j| < Real.pi / 4)
    (δs : ℝ) (hδs : 0 < δs) (htan : ∀ i j, |Real.tan (2 * θ i j)| ≤ δs) (hδth : δs < deltaTh r c)
    (uhat : ∀ i, F2Vec (mX i) → F2Vec (k i)) (e : ∀ i, F2Vec (mX i) → F2Vec (n i))
    (hML : ∀ i, IsMLDecoder (C i) (θ i) (uhat i)) (he : ∀ i, IsRecoveryFor (C i) (uhat i) (e i)) :
    Tendsto (fun i => (1 / 2 * Real.log (deltaTh r c / δs)) * ((C i).dZ : ℝ) - Real.log (n i : ℝ) -
        2 * Real.log ((2 : ℝ) ^ k i - 1)) atTop atTop →
      Tendsto (fun i => 1 - entFidelity (logicalChannel (C i) (θ i) (e i))) atTop (𝓝 0) := by sorry

end CoherentZThreshold
