-- Prove2me | Theorems.hex_e1.hex_37.Thm_GlobalTheory_ExpChartExpanding_hs_sum_smul
-- name    : GlobalTheory.ExpChartExpanding.hs_sum_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:10:37.098634+00:00
-- url     : https://prove2.me/theorems/e137e39c-17c3-5a0d-aa74-425aea2e7c8a
-- title:
--   Exp Chart Expanding: hs sum smul
-- statement:
--   The Exp Chart Expanding construction uses the hs sum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrderedProductExpExpandingRealSmul.lean#L155-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrderedProductExpExpandingRealSmul.lean#L155-L167

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.ExpChartExpanding

theorem GlobalTheory.ExpChartExpanding.hs_sum_smul {n m : ℕ} (E : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, ((E i * (E j)ᴴ).trace).re = if i = j then 1 else 0) (d : Fin m → ℝ) :
    hs (∑ i, d i • E i) = ∑ i, d i ^ 2 := by sorry
