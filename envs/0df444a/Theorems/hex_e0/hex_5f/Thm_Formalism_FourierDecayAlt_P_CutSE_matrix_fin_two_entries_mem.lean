-- Prove2me | Theorems.hex_e0.hex_5f.Thm_Formalism_FourierDecayAlt_P_CutSE_matrix_fin_two_entries_mem
-- name    : Formalism.FourierDecayAlt.P.CutSE.matrix_fin_two_entries_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:56:30.657769+00:00
-- url     : https://prove2.me/theorems/e05f7f2e-d17b-54f4-b601-5b8a28c4e74d
-- title:
--   Cut SE: matrix fin two entries mem
-- statement:
--   The Cut SE construction uses the matrix fin two entries mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDIdentSpec.lean#L314-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDIdentSpec.lean#L314-L316

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {A : Type} [Ring A] [Algebra ℂ A] (S : Subalgebra ℂ A)

theorem Formalism.FourierDecayAlt.P.CutSE.matrix_fin_two_entries_mem {M : Matrix (Fin 2) (Fin 2) A} (h00 : M 0 0 ∈ S) (h01 : M 0 1 ∈ S) (h10 : M 1 0 ∈ S)
    (h11 : M 1 1 ∈ S) : ∀ i j, M i j ∈ S := by sorry
