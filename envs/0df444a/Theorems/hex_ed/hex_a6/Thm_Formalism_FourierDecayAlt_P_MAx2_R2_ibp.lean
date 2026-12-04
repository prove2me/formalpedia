-- Prove2me | Theorems.hex_ed.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ibp
-- name    : Formalism.FourierDecayAlt.P.MAx2.R2.ibp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:39:23.54619+00:00
-- url     : https://prove2.me/theorems/eda694c7-bd6f-5c2a-a7ca-2f57c28bfb33
-- title:
--   R2: ibp
-- statement:
--   The R2 construction uses the ibp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SquareIntegrableGammaZetabarInv.lean#L233-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SquareIntegrableGammaZetabarInv.lean#L233-L273

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.R2
open Formalism.FourierDecayAlt.MA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}

theorem Formalism.FourierDecayAlt.P.MAx2.R2.ibp (hτ : 1 ≤ τ) {h : S τ} {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ q : Qp 0 τ, Complex.normSq q.1.2 - τ ≤ ε → ev h q = 0)
    (b0 : Bd (-3) h) (b1 : Bd (-3) (th h)) (b2 : Bd (-3) (thb h)) :
    ∫ q, ev (zi * th h) q ∂mu0 0 τ = 0 ∧ ∫ q, ev (zbi * thb h) q ∂mu0 0 τ = 0 := by sorry
