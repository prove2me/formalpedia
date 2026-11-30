-- Prove2me | Theorems.hex_ef.hex_42.Thm_Formalism_MainNotions_BridgeCPX_inv_natPow_rpow_neg_half_even_eq_pow
-- name    : Formalism.MainNotions.BridgeCPX.inv_natPow_rpow_neg_half_even_eq_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:01:14.537428+00:00
-- url     : https://prove2.me/theorems/ef424dd2-3d5f-4505-8004-d159ee3eb3de
-- title:
--   Bridge CPX: inv nat Pow rpow neg half even eq pow
-- statement:
--   The Bridge CPX construction uses the inv nat Pow rpow neg half even eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCPX.lean#L175-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCPX.lean#L175-L203

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ContDiff Convolution
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCPX
open Formalism.MainNotions.S Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem Formalism.MainNotions.BridgeCPX.inv_natPow_rpow_neg_half_even_eq_pow {A c x y : ℝ} (hA : 0 ≤ A) (hc : 1 ≤ c) (hx : 0 ≤ x) (h0 : x = 0 → y = 0) (hy0 : 0 ≤ y) (h0' : y = 0 → x = 0) (h : y ≤ c * x) :
    Real.sqrt x ^ (-A) ≤ Real.sqrt c ^ A * Real.sqrt y ^ (-A) := by sorry
