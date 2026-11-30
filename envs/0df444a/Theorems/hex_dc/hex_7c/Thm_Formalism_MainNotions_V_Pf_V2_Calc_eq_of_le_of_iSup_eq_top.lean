-- Prove2me | Theorems.hex_dc.hex_7c.Thm_Formalism_MainNotions_V_Pf_V2_Calc_eq_of_le_of_iSup_eq_top
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.eq_of_le_of_iSup_eq_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:07:45.365472+00:00
-- url     : https://prove2.me/theorems/dc7c4c4c-5a87-5c5c-8d30-369274783c95
-- title:
--   Calc: eq of le of i Sup eq top
-- statement:
--   The Calc construction uses the eq of le of i Sup eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleFin.lean#L199-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleFin.lean#L199-L220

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

theorem Formalism.MainNotions.V.Pf.V2.Calc.eq_of_le_of_iSup_eq_top {ι M : Type} [AddCommGroup M] [Module B M]
    {G H : ι → Submodule B M} (hle : ∀ i, G i ≤ H i) (hind : iSupIndep H)
    (htop : ⨆ i, G i = ⊤) (i : ι) : G i = H i := by sorry
