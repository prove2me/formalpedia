-- Prove2me | Theorems.hex_f4.hex_ff.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_bdd_cl
-- name    : Formalism.FourierDecayAlt.P.MAx2.R2.bdd_cl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:39:19.279492+00:00
-- url     : https://prove2.me/theorems/f4ff0b3d-e441-5799-ae00-4387598f97c7
-- title:
--   R2: bdd cl
-- statement:
--   The R2 construction uses the bdd cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SquareIntegrableGammaZetabarInv.lean#L666-L688
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SquareIntegrableGammaZetabarInv.lean#L666-L688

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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.R2
open Formalism.FourierDecayAlt.MA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
variable (b : ℕ)
variable {b}
variable {L : LevelData (A (Pb b) (DQ (Pb b))) 0} (hL : IsModelLevel (Pb b) (DQ (Pb b)) L)
include hL

theorem Formalism.FourierDecayAlt.P.MAx2.R2.bdd_cl {a} (ha : a ∈ Submonoid.closure (bddSet (Pb b) L)) :
    ∀ {K} {f : M.Ty (Pb b) → S (Pb b).TT} (hf : ∀ π, Cl K (f π)) (π), Cl K (actA (Pb b) a f π) := by sorry
