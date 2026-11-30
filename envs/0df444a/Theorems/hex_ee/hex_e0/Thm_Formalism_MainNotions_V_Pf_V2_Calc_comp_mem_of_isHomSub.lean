-- Prove2me | Theorems.hex_ee.hex_e0.Thm_Formalism_MainNotions_V_Pf_V2_Calc_comp_mem_of_isHomSub
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.comp_mem_of_isHomSub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:06:44.331142+00:00
-- url     : https://prove2.me/theorems/eee0f813-529c-5838-ad62-eead80a4a313
-- title:
--   Calc: comp mem of is Hom Sub
-- statement:
--   The Calc construction uses the comp mem of is Hom Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleGr.lean#L186-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleGr.lean#L186-L212

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_49.hex_ea.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleGr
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
open DirectSum
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
  (𝒜 : Deg k → Submodule B R) (F : GMod B R k) [Decomposition F.gr]
variable [GradedAlgebra 𝒜]

theorem Formalism.MainNotions.V.Pf.V2.Calc.comp_mem_of_isHomSub
    (hs : ∀ {d m : Deg k} {a : R} {x : F.M}, a ∈ 𝒜 d → x ∈ F.gr m → a • x ∈ F.gr (d + m))
    {N : Submodule R F.M} (hN : F.IsHomSub N) {x : F.M} (hx : x ∈ N) (m : Deg k) :
    (decompose F.gr x m : F.M) ∈ N := by sorry
