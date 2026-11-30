-- Prove2me | Theorems.hex_f7.hex_54.Thm_GlobalTheory_LeadMinorTri_sum_fin_eq_sum_castLE_of_vanish
-- name    : GlobalTheory.LeadMinorTri.sum_fin_eq_sum_castLE_of_vanish
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:50:09.592783+00:00
-- url     : https://prove2.me/theorems/f75410e2-7bc7-5a94-a79f-1167002ef644
-- title:
--   Lead Minor Tri: sum fin eq sum cast LE of vanish
-- statement:
--   The Lead Minor Tri construction uses the sum fin eq sum cast LE of vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumFinEqSumCastLEOfVanish.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumFinEqSumCastLEOfVanish.lean#L7-L15

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_3e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumFinEqSumCastLEOfVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.LeadMinorTri

theorem GlobalTheory.LeadMinorTri.sum_fin_eq_sum_castLE_of_vanish {n l : ℕ} (hl : l ≤ n) (f : Fin n → ℂ)
    (hf : ∀ k : Fin n, l ≤ k.val → f k = 0) :
    ∑ k, f k = ∑ k : Fin l, f (Fin.castLE hl k) := by sorry
