-- Prove2me | Theorems.hex_f0.hex_2a.Thm_WangWildeExactCost_eq_39
-- name    : WangWildeExactCost.eq_39
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:48.566401+00:00
-- url     : https://prove2.me/theorems/f02a545f-5096-5a6f-8cff-65744c61223a
-- title:
--   Eq. (39) — $E_{\rm PPT}(\hat\omega^\alpha)=\log_2(\alpha+1)$ for $\alpha\in[0,1]$
-- statement:
--   For every $\alpha\in[0,1]$, the state $\hat\omega^\alpha_{AB}=\alpha\Phi^2_{AB}+\frac{1-\alpha}2(|00\rangle\langle00|+|11\rangle\langle11|)$ of Eq. (36) has exact PPT entanglement cost $E_{\rm PPT}(\hat\omega^\alpha_{AB})=\log_2(\alpha+1)$.
--
--   Differences from the source:
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: completely-PPT-preserving channel: P a channel and T_{B'} ∘ P ∘ T_B completely positive → P an IsTraceClassChannel and id_k ⊗ (T_{B'} ∘ P ∘ T_B) maps positive finitely supported kernels to positive kernels for every k; reason: in infinite dimension the partial transpose of a trace-class operator need not be trace class, so T∘P∘T is evaluated where it is defined (finitely supported inputs, which determine complete positivity of a normal map); identical in finite dimension
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Eq. (39), p. 6

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs
import Definitions.hex_68.hex_f3.Def_WangWildeExactCost_Channels

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Eq. (39)** (arXiv:1809.09592v2, p. 6). For `α ∈ [0, 1]`, `E_PPT(ω̂^α) = log₂(α + 1)`. -/
theorem eq_39 (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    stateCost (omegaHat α) = ((Real.logb 2 (α + 1) : ℝ) : EReal) := by sorry

end WangWildeExactCost
