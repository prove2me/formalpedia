-- Prove2me | Theorems.hex_e0.hex_de.Thm_OptLindbladSim_remark_8_2
-- name    : OptLindbladSim.remark_8_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:47:43.84689+00:00
-- url     : https://prove2.me/theorems/e0dec06c-d122-53e5-9926-ddb2efa85bcf
-- title:
--   Remark 8.2 — Lipschitz H and B give ‖L_s − L_r‖_⋄ ≤ (2L_H + 4α_B L_B)|s − r|, i.e. (96) with L_L = 2L_H + 4α_B L_B
-- statement:
--   Let $H(s)$ be Hermitian and $\|B(s)\|\le\alpha_B$ for $s\in[0,T]$, and suppose $\|H(s)-H(r)\|\le L_H|s-r|$ and $\|B(s)-B(r)\|\le L_B|s-r|$ for all $r,s\in[0,T]$. Then $\|\mathcal L_s-\mathcal L_r\|_\diamond\le(2L_H+4\alpha_BL_B)|s-r|$ for all $r,s\in[0,T]$, i.e. the Lipschitz clause of (96) holds with $L_L=2L_H+4\alpha_BL_B$.
--
--   Differences from the source:
--   - generalization: H_S = (ℂ²)^{⊗s} → an arbitrary finite index type ι; reason: the estimate is about operators on H_S
--   - reading: "Then (96) holds with L_L = 2L_H + 4α_B L_B" → the Lipschitz clause of (96), assuming ‖B(s)‖ ≤ α_B on [0, T] and H(s) Hermitian; reason: the norm bounds of (96) are not consequences of Lipschitz continuity; the remark's verification uses ‖B_s‖, ‖B_r‖ ≤ α_B (p. 35)
--   - encoding: ‖·‖_⋄ (diamond norm) → the published RandomDimReduction.Channel.diamond, an [0,∞]-valued supremum over a reference of the input dimension, compared with ENNReal.ofReal of the bound; reason: for linear maps it equals the usual (unhalved) diamond norm; no junk value
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Remark 8.2, p. 35

import Definitions.hex_9d.hex_0d.Def_OptLindbladSim_TimeDependent

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

/-- Remark 8.2 (Lipschitz bounds from `H` and `B`), arXiv:2609.18757v2, p. 35: if `H(s)` is
Hermitian, `‖B(s)‖ ≤ α_B` on `[0, T]`, and `H`, `B` are Lipschitz on `[0, T]` with constants `L_H`,
`L_B`, then `‖L_s − L_r‖_⋄ ≤ (2L_H + 4α_B L_B)|s − r|` for all `r, s ∈ [0, T]`, i.e. (96) holds
with `L_L = 2L_H + 4α_B L_B`. -/
theorem remark_8_2 {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (H : ℝ → Op ι)
    (L : ℝ → Fin m → Op ι) (T αB LH LB : ℝ)
    (hH : ∀ s ∈ Set.Icc 0 T, (H s).IsHermitian)
    (hB : ∀ s ∈ Set.Icc 0 T, spectral (stackB (L s)) ≤ αB)
    (hLH : ∀ r ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, spectral (H s - H r) ≤ LH * |s - r|)
    (hLB : ∀ r ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T,
      spectral (stackB (L s) - stackB (L r)) ≤ LB * |s - r|) :
    ∀ r ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T,
      RandomDimReduction.Channel.diamond
          (fun X => lindApply (H s) (L s) X - lindApply (H r) (L r) X) ≤
        ENNReal.ofReal ((2 * LH + 4 * αB * LB) * |s - r|) := by sorry

end OptLindbladSim
