-- Prove2me | Theorems.hex_f6.hex_c1.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_bsetting_of
-- name    : Formalism.MainNotions.S.Pv.AmpDDPf.bsetting_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:34:47.611933+00:00
-- url     : https://prove2.me/theorems/f6c1841b-50e3-5462-93c3-93ffac2443f4
-- title:
--   Amp DDPf: bsetting of
-- statement:
--   The Amp DDPf construction uses the bsetting of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/RStabInv.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/RStabInv.lean#L15-L22

import Definitions.hex_65.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpOrbOfAmpDD
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_b5.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_RStabInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.QuantumDeterminants

theorem Formalism.MainNotions.S.Pv.AmpDDPf.bsetting_of (k r : ℕ) (hk : 1 ≤ k) (z z' : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z ∧ 0 < Tz k r z)
    (hz' : inWb k r z' ∧ 0 < Tz k r z') :
    ∃ D : Formalism.FourierDecayAlt.B.RealPlaceData k r ℂ ℂ, D.z = z ∧ D.z' = z' := by sorry
