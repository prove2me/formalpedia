-- Prove2me | Theorems.hex_e3.hex_31.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E7_admissible_tail_of_cons_mem_ideal
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.E7.admissible_tail_of_cons_mem_ideal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:06:17.588158+00:00
-- url     : https://prove2.me/theorems/e3314d83-7d8e-5525-9ec7-77c50458daa0
-- title:
--   E7: admissible tail of cons mem ideal
-- statement:
--   The E7 construction uses the admissible tail of cons mem ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/EulerAdditivityInSection.lean#L120-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/EulerAdditivityInSection.lean#L120-L126

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_10.hex_41.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityInSection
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
open Formalism.MainNotions.V.Pf.V2.Calc.E7
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]

theorem Formalism.MainNotions.V.Pf.V2.Calc.E7.admissible_tail_of_cons_mem_ideal [IsLocalRing B] (𝒜 : Deg k → Submodule B R) {δ : Deg k} {σ : R}
    {ts : List (Deg k × R)} {J J' : Ideal R} (h : admitted 𝒜 ((δ, σ) :: ts) J) (hJ : J ≤ J')
    (hσ : σ ∈ J') : admitted 𝒜 ts J' := by sorry
