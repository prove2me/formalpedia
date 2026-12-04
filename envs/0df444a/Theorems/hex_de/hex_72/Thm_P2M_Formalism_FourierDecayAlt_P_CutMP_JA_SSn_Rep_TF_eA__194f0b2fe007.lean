-- Prove2me | Theorems.hex_de.hex_72.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_eA__194f0b2fe007
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_eA__194f0b2fe007
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:07:10.663533+00:00
-- url     : https://prove2.me/theorems/de7261e6-2d63-52cb-b919-9d9bb0d5d9cf
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Rep TF e A  194f0b2fe007: P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Rep TF e A  194f0b2fe007
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Rep TF e A  194f0b2fe007 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Rep TF e A  194f0b2fe007 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepThtFacts.lean#L676-L684
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepThtFacts.lean#L676-L684

import Definitions.hex_84.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCut
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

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
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {z z' : Fin (2 * r + k + 1) → ℂ}
  {π : B.Mat k r → (Wp →L[ℂ] Wp)} {π' : B.Mat k r → (Wq →L[ℂ] Wq)}

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_eA__194f0b2fe007 (hz : inWb k r z) (hT : 0 < Tz k r z) (hR : Qr.IsRepW k r z π) {F : Fin k → Fin (2 * r + k + 1) → ℂ}
    (hF : Q.IsFrameOf k r [z] F) (p : Fin k) (a : Fin (2 * r + k + 1) → ℂ) :
    P.QrD.ecOp π (ebM k r (SSn.prWv k r z a) (F p)) =
      ∑ s, herm (Hpk k r) a (F s) • P.QrD.ecOp π (Q.unitB (Hpk k r) F s p) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«JA».«SSn».«Rep».«TF».«eA'» := P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_eA__194f0b2fe007
