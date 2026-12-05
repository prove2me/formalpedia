-- Prove2me | solution 1 for Nonadditivity.SMPhysicalSecants.wide_mask_secants
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:56:57.46405+00:00
-- url     : https://prove2.me/submissions/b3798c32-cb1f-4fb6-b33e-b2a8088e6277

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_32.hex_48.Def_CapacityGap_CatalogueSharpParameters
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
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
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fintype.Basic
import Theorems.hex_1f.hex_98.Thm_Nonadditivity_MaskConvexity_deficit_supermodular
import Theorems.hex_20.hex_39.Thm_Nonadditivity_MaskDerivative_mean_convex
import Theorems.hex_70.hex_56.Thm_Nonadditivity_QualitativeParameters_wide_channel_parameters
import Theorems.hex_b0.hex_93.Thm_Nonadditivity_SMFiniteContact_wide_secants
import Theorems.hex_f8.hex_45.Thm_Nonadditivity_SMPhysicalSecants_mask_contact

namespace Complex
end Complex

namespace Matrix
end Matrix

namespace Nonadditivity.Collision
end Nonadditivity.Collision

namespace Nonadditivity.EntropyTwirl
end Nonadditivity.EntropyTwirl

namespace Nonadditivity.FlagEntropy
end Nonadditivity.FlagEntropy

namespace QIT.Channel
end QIT.Channel

namespace QIT.Classical
end QIT.Classical

namespace QIT.Ensemble
end QIT.Ensemble

namespace QIT.HermitianMatrix
end QIT.HermitianMatrix

namespace QIT.HypothesisTesting.Audenaert
end QIT.HypothesisTesting.Audenaert

namespace QIT.LinearIsometry
end QIT.LinearIsometry

namespace QIT.LinearMap
end QIT.LinearMap

namespace QIT.Matrix
end QIT.Matrix

namespace QIT.MatrixMap
end QIT.MatrixMap

namespace QIT.POVM
end QIT.POVM

namespace QIT.PureVector
end QIT.PureVector

namespace QIT.ReferenceIsometry
end QIT.ReferenceIsometry

namespace QIT.ReferenceUnitary
end QIT.ReferenceUnitary

namespace QIT.SchattenOrder
end QIT.SchattenOrder

namespace QIT.State
end QIT.State

namespace QIT.SubnormalizedState
end QIT.SubnormalizedState

/-! Differentiating the independent mask distribution. All derivatives here
are polynomial identities, including at the endpoints. -/
namespace Nonadditivity.MaskDerivative
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]









private theorem coordinate (p : ℝ) (f : (I → Bool) → ℝ) (i : I) :
    (∑ b : I → Bool, Nonadditivity.MaskDerivative.omitWeight p i b * (if b i then (1:ℝ) else -1) * f b) =
      mean (increment f i) p := by
  classical
  let E := Equiv.funSplitAt i Bool
  let form (x : Bool) (a : {j : I // j ≠ i} → Bool) := E.symm (x,a)
  have at_i (x) (a) : form x a i = x := by simp [form, E]
  have elsewhere (x) (a) (j : I) (h : j ≠ i) : form x a j = a ⟨j,h⟩ := by
    simp [form,E,h]
  have upd (x y) (a) : Function.update (form x a) i y = form y a := by
    funext j
    by_cases h : j = i
    · subst j; simp [at_i]
    · simp [Function.update_of_ne h, elsewhere _ _ _ h]
  have om (x) (a) : Nonadditivity.MaskDerivative.omitWeight p i (form x a) = Nonadditivity.MaskDerivative.omitWeight p i (form false a) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [elsewhere _ _ _ (Finset.ne_of_mem_erase hj)]
  have mass (x) (a) : (∏ j, bit p (form x a j)) = bit p x * Nonadditivity.MaskDerivative.omitWeight p i (form false a) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), at_i, ← om x a]
    rfl
  unfold mean
  rw [← E.symm.sum_comp, ← E.symm.sum_comp (fun b => (∏ j, bit p (b j)) * increment f i b),
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  change Nonadditivity.MaskDerivative.omitWeight p i (form true a) * _ * _ + Nonadditivity.MaskDerivative.omitWeight p i (form false a) * _ * _ = _
  simp only [show ∀ x, E.symm (x,a) = form x a from fun _ => rfl, increment, upd, at_i, om true]
  rw [mass true a, mass false a]
  simp only [bit, if_true, Bool.false_eq_true, if_false]
  ring

theorem mean_hasDerivAt (f : (I → Bool) → ℝ) (p : ℝ) :
    HasDerivAt (mean f) (∑ i, mean (increment f i) p) p := by
  have db (x : Bool) : HasDerivAt (fun s => bit s x) (if x then 1 else -1) p := by
    cases x
    · simpa [bit] using (hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p)
    · simpa [bit] using hasDerivAt_id p
  have h := HasDerivAt.fun_sum (u := (univ : Finset (I → Bool))) (fun b _ =>
    (HasDerivAt.fun_finsetProd (u := univ) (fun i _ => db (b i))).mul_const (f b))
  convert h using 1
  simp only [smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => (coordinate p f i).symm)







end
end Nonadditivity.MaskDerivative

/-! The Bernoulli entropy deficit of the physical masked Kraus channel. -/
noncomputable section
namespace Nonadditivity.MaskConvexity
open Channels Entropy MaskDerivative
open scoped Matrix
variable {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p



theorem deficit_convex (U : V → unitary (Matrix d d ℂ)) (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • W v)
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * U z = c • (U (y+z) : Matrix d d ℂ))
    (ρ : DensityMatrix d) :
    ConvexOn ℝ (Set.Icc 0 1) (mean (fun b => Real.log (Fintype.card d) -
      ((MaskAction.conditionalChannel b U).output ρ).vonNeumann)) := by
  exact mean_convex _ (deficit_supermodular U W hcard horth hconj hmul ρ)

end Nonadditivity.MaskConvexity

end

/-! Finite slope and enlargement estimates under near-saturation, for the
physical mask channel and its actual input, with the same step in both tests. -/

open Nonadditivity
open Nonadditivity.SMPhysicalSecants
open Entropy Contact MaskDerivative PhysicalSprinkling Finset DeterministicCatalogue

theorem solution {p N : ℕ} [Fact p.Prime] {d : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p N d) (ρ : DensityMatrix d) (Q : QualitativeParameters.Bounds p)
    (hN : 0 < N) {ε θ : ℝ} (big : 336 ≤ Q.L) (hθ : 0 < θ) (hθ' : Q.l+2*θ ≤ 0.55)
    (radial : (∑ v, Q.u^(univ.filter (fun i => v i ≠ 0)).card *
      Complex.normSq (ρ.matrix*P.W v).trace) ≤
      (2:ℝ)^((N:ℝ)*(Real.logb 2 (1+Q.k*Q.u^2)/2+ε))) :
    let h := fun v => mean (deficit P ρ) v / ((N:ℝ)*Real.log 2)
    let W := Real.logb 2 ((p:ℝ)/Q.root)
    let x := ((10^6*Q.L)^4)⁻¹
    let s := sharpShortfall p
    let δ := Q.l*W-Real.logb 2 (1+Q.k*Q.u^2)/2+ε-h Q.l
    δ ≤ s → W-2*x ≤ deriv h Q.l ∧
      h (Q.l+2*θ)-h (Q.l+θ) ≤ θ*W+11.68*θ^2+s+2*θ*x := by
  intro h W x s δ sat
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have lp : 0<Q.L := by linarith
  have scale : 0 ≤ ((N:ℝ)*Real.log 2)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  have raw : ConvexOn ℝ (Set.Icc 0 1) (mean (deficit P ρ)) :=
    MaskConvexity.deficit_convex P.U P.W P.card P.orth P.conj P.mul ρ
  have convex : ConvexOn ℝ (Set.Icc 0 1) h := by
    simpa only [smul_eq_mul, h, div_eq_inv_mul] using raw.smul scale
  have pars := QualitativeParameters.wide_channel_parameters Q big
  have hr : 3 ≤ Real.sqrt p := by
    apply Real.le_sqrt_of_sq_le
    rw [Q.L_eq] at big
    linarith only [big,Real.log_le_sub_one_of_pos hp]
  have rp : 0 < Real.sqrt p := by linarith
  have xp : 0 < x := by dsimp [x]; positivity
  have xsmall : x ≤ 0.05 := by
    have a : 10 ≤ 10^6*Q.L := by linarith only [big]
    have ap := pow_le_pow_left₀ (by norm_num : 0≤(10:ℝ)) a 4
    apply (inv_le_iff_one_le_mul₀ (by positivity : 0<(10^6*Q.L)^4)).2
    nlinarith only [ap]
  let η := x/Real.sqrt p
  have hη : 0<η := div_pos xp rp
  have small : η ≤ 0.05 := (div_le_self xp.le (by linarith : 1≤Real.sqrt p)).trans xsmall
  have S := SMFiniteContact.wide_secants h (l:=Q.l) (rate:=W)
    (ceiling:=Q.l*W-Real.logb 2 (1+Q.k*Q.u^2)/2+ε)
    ⟨pars.1,pars.2.1⟩ hη small hθ hθ' convex
    ((mean_hasDerivAt (deficit P ρ) Q.l).div_const _).differentiableAt
    (fun v range => mask_contact P ρ Q hN (by linarith [range.1]) (by linarith [range.2]) radial)
  change W-2.92*η-δ/η ≤ deriv h Q.l ∧
    h (Q.l+2*θ)-h (Q.l+θ) ≤ θ*W+11.68*θ^2+δ+θ*(2.92*η+δ/η) at S
  have ratio : δ/η ≤ x := by
    apply (div_le_iff₀ hη).2
    apply sat.trans_eq
    dsimp only [s,sharpShortfall,x,η]
    rw [←Q.L_eq]
    simp only [mul_inv,div_eq_mul_inv]
    ring
  have step : 2.92*η ≤ x := by
    change 2.92*(x/Real.sqrt p) ≤ x
    rw [←mul_div_assoc,div_le_iff₀ rp]
    nlinarith only [mul_le_mul_of_nonneg_left hr xp.le,xp]
  refine ⟨by linarith only [S.1,step,ratio],?_⟩
  linarith only [S.2,sat,mul_le_mul_of_nonneg_left (show 2.92*η+δ/η ≤ 2*x by
    linarith only [step,ratio]) hθ.le,mul_assoc θ 2 x,mul_comm θ 2]
