-- Prove2me | Theorems.hex_f2.hex_17.Thm_GlobalTheory_UnramDiscr_ine_le_fixingSubgroup
-- name    : GlobalTheory.UnramDiscr.ine_le_fixingSubgroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:43:19.092312+00:00
-- url     : https://prove2.me/theorems/f21732f7-4d16-5b03-b0ee-914c40d425d9
-- title:
--   Unram Discr: ine le fixing Subgroup
-- statement:
--   The Unram Discr construction uses the ine le fixing Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IneLeFixingSubgroup.lean#L80-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IneLeFixingSubgroup.lean#L80-L94

import Mathlib
import Definitions.hex_03.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_ScaledValuations_ValuationApplyLtOneIff
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IneLeFixingSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.UnramDiscr

theorem GlobalTheory.UnramDiscr.ine_le_fixingSubgroup :
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (q : ℕ), q.Prime →
      ¬ ((q : ℤ) ∣ discr K) → ∀ A : ValuationSubring (AlgebraicClosure ℚ),
      Formalism.MainNotions.V.Lang.IsPlaceAbove ℚ A q →
      Formalism.MainNotions.V.Lang.Ine (F := ℚ) A ≤ K.fixingSubgroup := by sorry
