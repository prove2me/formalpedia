-- Prove2me | Theorems.hex_f6.hex_4f.Thm_Formalism_MainNotions_V_Pf_V2_Calc_GMod_IsGr_eventually_gr_le
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.GMod.IsGr.eventually_gr_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:07:00.485382+00:00
-- url     : https://prove2.me/theorems/f64f6d07-edab-42d7-856f-839baf1a4595
-- title:
--   Is Gr: eventually gr le
-- statement:
--   The Is Gr construction uses the eventually gr le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleFin.lean#L314-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleFin.lean#L314-L332

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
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
variable {𝒜 : Deg k → Submodule B R}

theorem Formalism.MainNotions.V.Pf.V2.Calc.GMod.IsGr.eventually_gr_le [IsLocalRing B] (h : Std 𝒜) (h𝒜 : ⨆ d, 𝒜 d = ⊤)
    {F : GMod B R k} (hF : F.IsGr 𝒜) (N : ℕ) :
    ∀ᶠ m in atTop, ∀ y ∈ F.gr m, y ∈ (Irr 𝒜 ^ N • (⊤ : Submodule R F.M)) := by sorry
