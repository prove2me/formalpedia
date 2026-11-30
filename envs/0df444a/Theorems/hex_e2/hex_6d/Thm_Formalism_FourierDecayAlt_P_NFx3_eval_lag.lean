-- Prove2me | Theorems.hex_e2.hex_6d.Thm_Formalism_FourierDecayAlt_P_NFx3_eval_lag
-- name    : Formalism.FourierDecayAlt.P.NFx3.eval_lag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:49:17.336484+00:00
-- url     : https://prove2.me/theorems/e26de6d8-29cf-401f-9f9d-94403ba42464
-- title:
--   NFx3: eval lag
-- statement:
--   The NFx3 construction uses the eval lag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L196-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L196-L207

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF

theorem Formalism.FourierDecayAlt.P.NFx3.eval_lag {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℂ) (hx : ∀ ρ σ, ρ ≠ σ → x ρ ≠ x σ) (ρ σ : ι) :
    (lag x ρ).eval (x σ) = if σ = ρ then 1 else 0 := by sorry
