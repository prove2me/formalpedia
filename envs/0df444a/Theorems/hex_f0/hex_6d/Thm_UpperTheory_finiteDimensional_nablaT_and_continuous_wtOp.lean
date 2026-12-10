-- Prove2me | Theorems.hex_f0.hex_6d.Thm_UpperTheory_finiteDimensional_nablaT_and_continuous_wtOp
-- name    : UpperTheory.finiteDimensional_nablaT_and_continuous_wtOp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:09:15.868772+00:00
-- url     : https://prove2.me/theorems/f06dae45-2715-5930-a67a-2144be94e584
-- title:
--   Upper Theory: finite Dimensional nabla T and continuous wt Op
-- statement:
--   The Upper Theory construction uses the finite Dimensional nabla T and continuous wt Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FiniteDimensionalNablaTAndContinuousWtOp.lean#L71-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FiniteDimensionalNablaTAndContinuousWtOp.lean#L71-L95

import Mathlib
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearActionDualWeylTensor
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_37.hex_e7.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteDimensionalNablaTAndContinuousWtOp
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.FrameAut Formalism.CohomologicalDescent.DepthNonnegative

theorem UpperTheory.finiteDimensional_nablaT_and_continuous_wtOp :
    ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (mu : ι → ℕ → ℕ) (sh : ι → ℤ),
        FiniteDimensional ℂ (NablaT ℂ n mu) ∧ ∀ (ℓ : NablaT ℂ n mu →ₗ[ℂ] ℂ) (u : NablaT ℂ n mu),
          Continuous fun g : ι → GL (Fin n) ℂ => ℓ (wtOp ℂ n mu sh g u) := by sorry
