-- Prove2me | Theorems.hex_e0.hex_1f.Thm_Formalism_FourierDecayAlt_P_PBH_conj_inverse_block_apply
-- name    : Formalism.FourierDecayAlt.P.PBH.conj_inverse_block_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T06:52:22.827158+00:00
-- url     : https://prove2.me/theorems/e01f0ffd-28a7-5d6a-93bf-cb1b8ddc8f99
-- title:
--   PBH: conj inverse block apply
-- statement:
--   The PBH construction uses the conj inverse block apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L304-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L304-L309

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.PBH.conj_inverse_block_apply (x : U.RC k j (1 + ρ)) (a b : Fin (j + 1)) :
    (G.wMat (j + 1) * (qL x)ᴴ⁻¹ * G.wMat (j + 1)) a b =
      U.blk2 1 0 (-(Matrix.of (aC x))) 1 a.rev b.rev := by sorry
