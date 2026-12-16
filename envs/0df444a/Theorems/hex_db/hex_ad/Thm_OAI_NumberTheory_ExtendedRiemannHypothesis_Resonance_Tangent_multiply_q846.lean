-- Prove2me | Theorems.hex_db.hex_ad.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_multiply_q846
-- name    : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.multiply_q846
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T16:46:16.912084+00:00
-- url     : https://prove2.me/theorems/dbadb9b9-5a14-5ca0-9b3f-6174135e0329
-- title:
--   OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.multiply_q846: intermediate lemma from OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.multiply` of [lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Multiply.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Multiply.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent`, with `open OAI.NumberTheory.Transcendence.Tensor (Plane)`, `open Probes (Depth)`, `open Params (Bin)`):
--
--   ```lean
--   theorem multiply_q846
--       (hik : i + 1 ≤ p.k) (hx : Ready p D 1 x) (hy : Ready p D i y)
--       (hb : High p (lift D x) (off b)) (hc : High p (lift D y) (off c))
--       (hd : l.Tight 1 (l.rep D 1 x) (down p)) (hu : l.Tight i (l.rep D i y) (up p))
--       (hs : ∀ w, w ∈ s ↔ b.Retain c w (i + 1))
--       (hz : ∀ w ∈ s, Ready p D (i + 1) (z w))
--       (hw : ∀ w, High p (lift D (z w)) (off w)) (he : ∑ w, z w = x * y) :
--       l.Cong (i + 1) (∑ w ∈ s, l.rep D (i + 1) (z w)) (l.rep D 1 x * l.rep D i y)
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Sig`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi` (definitions bundle `OAIQ846ER001` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Depth` (definitions bundle `OAIQ846ER007` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin.Retain` (definitions bundle `OAIQ846ER014` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Vec` (definitions bundle `OAIQ846ER016` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Cong`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.High`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Ready`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Tight`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.lift` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.off` (definitions bundle `OAIQ846ER027` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.down`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.rep` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.up` (definitions bundle `OAIQ846ER041` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.depthTransfer_q846` of this split imports it.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Multiply.lean (declaration OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.multiply)

import Lean
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Prod
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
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
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Definitions.hex_ba.hex_c3.Def_OAIQ846ER041

section

attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

open Params (Bin)

variable {i : ℕ} {b c w : p.Bin} {P Q : Plane}

variable {x y : Sig n E (ZMod q)} {z : p.Bin → Sig n E (ZMod q)} {s : Finset p.Bin}

theorem multiply_q846
    (hik : i + 1 ≤ p.k) (hx : Ready p D 1 x) (hy : Ready p D i y)
    (hb : High p (lift D x) (off b)) (hc : High p (lift D y) (off c))
    (hd : l.Tight 1 (l.rep D 1 x) (down p)) (hu : l.Tight i (l.rep D i y) (up p))
    (hs : ∀ w, w ∈ s ↔ b.Retain c w (i + 1))
    (hz : ∀ w ∈ s, Ready p D (i + 1) (z w))
    (hw : ∀ w, High p (lift D (z w)) (off w)) (he : ∑ w, z w = x * y) :
    l.Cong (i + 1) (∑ w ∈ s, l.rep D (i + 1) (z w)) (l.rep D 1 x * l.rep D i y) := by
  sorry

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end
