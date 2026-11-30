-- Prove2me | Theorems.hex_db.hex_68.Thm_P2M_Formalism_MainNotions_V_Pf_V2_Calc_E1_g_gr__dc3882b1b774
-- name    : P2M_Formalism_MainNotions_V_Pf_V2_Calc_E1_g_gr__dc3882b1b774
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:07:00.571327+00:00
-- url     : https://prove2.me/theorems/db681556-6edc-5cb6-8de8-6b160b5eb3fe
-- title:
--   P2 M Formalism Main Notions V Pf V2 Calc E1 g gr  dc3882b1b774: P2 M Formalism Main Notions V Pf V2 Calc E1 g gr  dc3882b1b774
-- statement:
--   The P2 M Formalism Main Notions V Pf V2 Calc E1 g gr  dc3882b1b774 construction uses the P2 M Formalism Main Notions V Pf V2 Calc E1 g gr  dc3882b1b774 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/EulerAdditivityExactSequence.lean#L187-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/EulerAdditivityExactSequence.lean#L187-L190

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_37.hex_c5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence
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
open Formalism.MainNotions.V.Pf.V2.Calc.E1
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {F' F F'' : GMod B R k} (S : SES F' F F'') (s : R) (d : Deg k)

theorem P2M_Formalism_MainNotions_V_Pf_V2_Calc_E1_g_gr__dc3882b1b774 : ∀ m, ∀ x ∈ F.gr m, S.g x ∈ F''.gr m := by sorry

alias «Formalism».«MainNotions».«V».«Pf».«V2».«Calc».«E1».«g_gr'» := P2M_Formalism_MainNotions_V_Pf_V2_Calc_E1_g_gr__dc3882b1b774
