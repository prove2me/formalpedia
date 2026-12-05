-- Prove2me | solution 1 for Nonadditivity.Collision.entropy_bound_of_full_rank
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:33:28.973338+00:00
-- url     : https://prove2.me/submissions/1790ce95-4d39-4b07-86c9-e7f62ab97bb1

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_fb.hex_da.Def_CapacityGap_CollisionAffinity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_fe.hex_50.Thm_QIT_State_vonNeumann_continuous
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Canonical maximally mixed states

The normalized maximally mixed state and its state-level matrix, positivity,
marginal, and square-root identities live here so that protocol and entropy
modules can consume them without owning the construction.
-/


open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

namespace QIT

universe u v

noncomputable section

namespace State

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]





/-- The canonical maximally mixed state is positive definite on a nonempty
finite system. -/
theorem maximallyMixed_posDef [Nonempty a] :
    (maximallyMixed a).matrix.PosDef := by
  rw [maximallyMixed_matrix]
  have hcard_pos : 0 < ((Fintype.card a : ℝ)⁻¹) := by
    exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr inferInstance)
  have hcardC_pos : (0 : ℂ) < (((Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast hcard_pos
  simpa using
    (Matrix.PosDef.smul (Matrix.PosDef.one : (1 : CMatrix a).PosDef) hcardC_pos)





















end State

end
end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# High-alpha sandwiched Renyi DPI support

Beigi/rotated-Kraus high-alpha route, endpoint support, and `one_lt` channel
DPI reductions.
-/

section

open scoped ComplexOrder MatrixOrder NNReal

open Matrix

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

namespace State

open RenyiDPI.Statement





















































































































section BeigiInputOperatorEndpoint

open scoped Matrix.Norms.L2Operator











end BeigiInputOperatorEndpoint





section BeigiClosedStripBoundedness

open scoped Matrix.Norms.L2Operator























end BeigiClosedStripBoundedness

















































/-- Mixing any state with positive weight of a full-rank noise state gives a
full-rank state. -/
theorem regularizedWithState_posDef_of_noise
    (ρ ω : State a) (hω : ω.matrix.PosDef) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεpos : 0 < ε) :
    (regularizedWithState ρ ω ε hε0 hε1).matrix.PosDef := by
  unfold regularizedWithState regularizedStateMatrix
  have hleft : (0 : ℂ) ≤ ((1 - ε : ℝ) : ℂ) := by
    exact_mod_cast sub_nonneg.mpr hε1
  have hright : (0 : ℂ) < ((ε : ℝ) : ℂ) := by
    exact_mod_cast hεpos
  exact Matrix.PosDef.posSemidef_add
    (Matrix.PosSemidef.smul ρ.pos hleft)
    (Matrix.PosDef.smul hω hright)



























































































































end State

end

end QIT

end

/-! The physical sandwiched collision trace in the conditional entropy bound. -/

open Nonadditivity
open Nonadditivity.Collision
open Channels Filter
open scoped Matrix MatrixOrder ComplexOrder Topology

theorem solution {d I F : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    [Fintype I] [Fintype F] (T : F → KrausChannel d d I) (w : F → ℝ) (B R : ℝ)
    (hf : ∀ ρ : Entropy.DensityMatrix d, ρ.matrix.PosDef →
      (∑ f, w f*(B-((T f).output ρ).vonNeumann)) ≤ R) (ρ : Entropy.DensityMatrix d) :
    (∑ f, w f*(B-((T f).output ρ).vonNeumann)) ≤ R := by
  classical
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε1 (n : ℕ) : ε n ≤ 1 := by
    apply (div_le_iff₀ (show 0 < (n:ℝ)+1 by positivity)).2
    simp
  let μ := QIT.State.maximallyMixed d
  let r (n : ℕ) := QIT.State.regularizedWithState (FlagEntropy.toState ρ) μ (ε n) (hε n).le (hε1 n)
  let a (n : ℕ) : Entropy.DensityMatrix d := ⟨(r n).matrix,(r n).pos,(r n).trace_eq_one⟩
  have hp (n : ℕ) : (a n).matrix.PosDef := QIT.State.regularizedWithState_posDef_of_noise
    _ _ QIT.State.maximallyMixed_posDef (hε n).le (hε1 n) (hε n)
  have h1 : Filter.Tendsto ε Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : Filter.Tendsto (fun n => (ε n : ℂ)) Filter.atTop (nhds 0) := by
    simpa using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp h1
  have hleft : Filter.Tendsto (fun n => (((1:ℝ)-ε n : ℝ):ℂ)) Filter.atTop (nhds (1:ℂ)) := by
    simpa only [Complex.ofReal_sub,Complex.ofReal_one,sub_zero] using
      ((tendsto_const_nhds (x := (1:ℂ))).sub hc)
  have hm : Filter.Tendsto (fun n => (a n).matrix) Filter.atTop (nhds ρ.matrix) := by
    convert (hleft.smul_const ρ.matrix).add (hc.smul_const μ.matrix) using 1
    simp
  have hstate (f : F) : Filter.Tendsto (fun n => FlagEntropy.toState ((T f).output (a n))) Filter.atTop
      (nhds (FlagEntropy.toState ((T f).output ρ))) := by
    apply (QIT.State.isEmbedding_matrix.tendsto_nhds_iff).2
    exact ((LinearMap.continuous_of_finiteDimensional (T f).linearMap).tendsto ρ.matrix).comp hm
  have he (f : F) : Filter.Tendsto (fun n => ((T f).output (a n)).vonNeumann) Filter.atTop
      (nhds ((T f).output ρ).vonNeumann) := by
    have h := ((QIT.State.vonNeumann_continuous.tendsto (FlagEntropy.toState ((T f).output ρ))).comp (hstate f)).mul_const (Real.log 2)
    simpa only [Function.comp_apply,FlagEntropy.toState_entropy] using h
  have hall := tendsto_finsetSum (Finset.univ : Finset F) (fun f _ =>
    (Filter.Tendsto.const_mul (w f) ((tendsto_const_nhds (x := B)).sub (he f))))
  exact le_of_tendsto' hall (fun n => hf (a n) (hp n))
