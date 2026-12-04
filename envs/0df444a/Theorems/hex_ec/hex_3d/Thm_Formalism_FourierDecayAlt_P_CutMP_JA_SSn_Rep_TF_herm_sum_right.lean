-- Prove2me | Theorems.hex_ec.hex_3d.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_herm_sum_right
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.herm_sum_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:07:09.411325+00:00
-- url     : https://prove2.me/theorems/ec3d110e-708e-5b94-a298-9fec1d27d8b6
-- title:
--   TF: herm sum right
-- statement:
--   The TF construction uses the herm sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepThtFacts.lean#L342-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepThtFacts.lean#L342-L349

import Definitions.hex_84.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCut
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_da.hex_7c.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_sum_right
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_f1.hex_6f.Thm_PI_PolynomialProperness_CoreW_herm_sum_right
import Theorems.hex_04.hex_f6.Thm_PI_PolynomialProperness_herm_sum_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.herm_sum_right {ι : Type*} (s : Finset ι) (x : Fin (2 * r + k + 1) → ℂ) (c : ι → ℂ)
    (w : ι → Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) x (∑ i ∈ s, c i • w i) = ∑ i ∈ s, star (c i) * herm (Hpk k r) x (w i) := by sorry
