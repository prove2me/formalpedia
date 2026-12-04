-- Prove2me | Theorems.hex_ec.hex_7f.Thm_P2M_Formalism_FourierDecayAlt_P_MAx2_J0_L2_of_le__73e4e83bee44
-- name    : P2M_Formalism_FourierDecayAlt_P_MAx2_J0_L2_of_le__73e4e83bee44
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:39:08.363224+00:00
-- url     : https://prove2.me/theorems/ec7fe07f-463b-588b-8175-5501eed66a7c
-- title:
--   P2 M Formalism Fourier Decay Alt P MAx2 J0 L2 of le  73e4e83bee44: P2 M Formalism Fourier Decay Alt P MAx2 J0 L2 of le  73e4e83bee44
-- statement:
--   The P2 M Formalism Fourier Decay Alt P MAx2 J0 L2 of le  73e4e83bee44 construction uses the P2 M Formalism Fourier Decay Alt P MAx2 J0 L2 of le  73e4e83bee44 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SquareIntegrableGammaZetabarInv.lean#L1882-L1883
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SquareIntegrableGammaZetabarInv.lean#L1882-L1883

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.J0
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}

theorem P2M_Formalism_FourierDecayAlt_P_MAx2_J0_L2_of_le__73e4e83bee44 {f g : S τ} (hg : L2 g) (C : ℝ) (h : ∀ q, ‖ev f q‖ ≤ C * ‖ev g q‖) : L2 f := by sorry

alias «Formalism».«FourierDecayAlt».«P».«MAx2».«J0».«L2».«of_le'» := P2M_Formalism_FourierDecayAlt_P_MAx2_J0_L2_of_le__73e4e83bee44
