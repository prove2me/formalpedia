-- Prove2me | Theorems.hex_dc.hex_92.Thm_ReciprocityTheory_ChartRestriction_DS_coefWeightedN
-- name    : ReciprocityTheory.ChartRestriction.DS.coefWeightedN
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:46:40.832159+00:00
-- url     : https://prove2.me/theorems/dc92fa66-36b9-5fd3-9706-8c817c21e5f1
-- title:
--   DS: coef Weighted N
-- statement:
--   The DS construction uses the coef Weighted N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/CoefWeightedG.lean#L14-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/CoefWeightedG.lean#L14-L62

import Definitions.hex_97.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefIntVG
import Definitions.hex_57.hex_e2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefIntCpt
import Definitions.hex_ba.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefDec
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_6e.hex_e9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefWeightedG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS

theorem ReciprocityTheory.ChartRestriction.DS.coefWeightedN {n : ℕ} (ε : Fin n → Bool) (lam : Fin n → ℝ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (hlam : Formalism.QuantumDeterminants.IsHCParam lam)
    (hDS : Formalism.MainNotions.S.IsDS ε lam σ) (w : H) (hw : Formalism.MainNotions.S.IsLowUnit ε lam σ w) (h : ℝ)
    (hgap : Formalism.QuantumDeterminants.GapAtLeast ε lam h) (N : ℝ) (hN : 0 ≤ N)
    (hthr : 1 ≤ S7.q0 ε → (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) + 1 < h ∧
      8 * Real.sqrt (2 * (S7.q0 ε : ℝ)) * (N + 2 * (n : ℝ) * S7.q0 ε) < h)
    (μ : Measure (Formalism.REAL.UJ ε)) [μ.IsHaarMeasure] :
    ∫⁻ g, ‖⟪w, σ (Formalism.MainNotions.S.uMat g) w⟫_ℂ‖ₑ *
        ENNReal.ofReal (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Formalism.MainNotions.S.uMat g)‖ ^ N) ∂μ < ⊤ := by sorry
