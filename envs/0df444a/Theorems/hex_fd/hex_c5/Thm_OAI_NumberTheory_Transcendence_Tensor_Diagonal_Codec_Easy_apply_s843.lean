-- Prove2me | Theorems.hex_fd.hex_c5.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_apply_s843
-- name    : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.apply_s843
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T23:50:30.653389+00:00
-- url     : https://prove2.me/theorems/fdc51c0b-cea3-50d2-9101-53aa43b24e1e
-- title:
--   OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.apply_s843: intermediate lemma from OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.truncated_height_inequality`, `OAI.NumberTheory.Vojta.height_bound_on_open` and `OAI.NumberTheory.Vojta.strong_bombieri_lang`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.apply` of [lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLogic.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLogic.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec`, with `open scoped Classical`):
--
--   ```lean
--   theorem Easy.apply_s843 {z : σ → ∀ i, A i} (h : (Codec.pi e).Easy w S k z) (i : I) :
--       (e i).Easy w S k (fun s => z s i)
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Signals`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.pi` (definitions bundle `OAIQ843VT003` of this split).
--
--   **Used by.** The proofs of `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.heightObstruction_s843`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep_s843`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.test_s843`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep_s843`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.digits_sign_s843`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.verifier_fast_s843`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.obtain_stage_s843`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.emissions_guessed_s843`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.test_pass_s843` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.test_sorted_s843` of this split import it.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLogic.lean (declaration OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.apply)

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_34.hex_d2.Def_OAIQ843VT003

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}

namespace Codec

variable {c : Codec α} {d : Codec β} {x y : σ → α}

section Pi
variable {A : I → Type} {e : ∀ i, Codec (A i)}

variable [Finite I]

theorem Easy.apply_s843 {z : σ → ∀ i, A i} (h : (Codec.pi e).Easy w S k z) (i : I) :
    (e i).Easy w S k (fun s => z s i) := by
  sorry

end Pi

end Codec

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end
