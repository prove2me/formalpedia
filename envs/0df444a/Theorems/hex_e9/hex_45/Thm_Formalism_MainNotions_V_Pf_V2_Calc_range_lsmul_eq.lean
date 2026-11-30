-- Prove2me | Theorems.hex_e9.hex_45.Thm_Formalism_MainNotions_V_Pf_V2_Calc_range_lsmul_eq
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.range_lsmul_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:15:23.014156+00:00
-- url     : https://prove2.me/theorems/e945790e-67a9-5a87-a93e-debe0f94d7cd
-- title:
--   Calc: range lsmul eq
-- statement:
--   The Calc construction uses the range lsmul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/UZGen.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/UZGen.lean#L47-L51

import Mathlib
import Definitions.hex_fb.hex_c6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityDegreeZero
import Definitions.hex_49.hex_ea.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleGr
import Definitions.hex_bd.hex_2d.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_UZGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]

theorem Formalism.MainNotions.V.Pf.V2.Calc.range_lsmul_eq (M : Type) [AddCommGroup M] [Module R M] (s : R) :
    LinearMap.range (LinearMap.lsmul R M s) = Ideal.span {s} • (⊤ : Submodule R M) := by sorry
