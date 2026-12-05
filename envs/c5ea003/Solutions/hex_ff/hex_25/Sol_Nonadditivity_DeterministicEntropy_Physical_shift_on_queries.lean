-- Prove2me | solution 1 for Nonadditivity.DeterministicEntropy.Physical.shift_on_queries
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:47:42.286634+00:00
-- url     : https://prove2.me/submissions/6fad8afe-6e94-4698-a2e1-7d87d2c06b2f

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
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
import Mathlib.Data.Fintype.Basic
import Theorems.hex_d0.hex_a7.Thm_Nonadditivity_DeterministicEntropy_Physical_fixed_expectation
import Theorems.hex_b1.hex_be.Thm_Nonadditivity_MaskAction_conditional_coefficient
import Theorems.hex_c5.hex_1f.Thm_Nonadditivity_MaskAffinity_adjacent_domination
import Theorems.hex_be.hex_a8.Thm_Nonadditivity_MaskIntersection_eq_of_coefficients
import Theorems.hex_0d.hex_bd.Thm_Nonadditivity_QueryLaw_sum
import Theorems.hex_7e.hex_e9.Thm_Nonadditivity_SMFiniteShift_effect_shift_penalty

/-! A test invariant under a mask twirl is invariant under every larger mask. -/
namespace Nonadditivity.SMFiniteShift
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A physical mask test stays invariant when further coordinates are retained. -/
theorem fixed_on_larger {p M : ℕ} [NeZero p] [Nonempty d]
    (S : PhysicalSprinkling.System p M d) (T U : Fin M → Bool)
    (extendsMask : ∀ i, T i = true → U i = true) (L : Matrix d d ℂ)
    (fixed : (MaskAction.conditionalChannel T S.U).map L = L) :
    (MaskAction.conditionalChannel U S.U).map L = L := by
  apply MaskIntersection.eq_of_coefficients S.W S.card S.orth
  intro v
  rw [MaskAction.conditional_coefficient S.U S.W S.conj]
  split_ifs with kept
  · rfl
  · have absent : ¬ ∀ i, v i ≠ 0 → T i = true :=
      fun ht => kept fun i hi => extendsMask i (ht i hi)
    simpa only [fixed, if_neg absent] using
      (MaskAction.conditional_coefficient S.U S.W S.conj T L v).symm

end Nonadditivity.SMFiniteShift

/-! Joint Bernoulli law of the two masks and a uniformly sampled eligible row. -/
noncomputable section
namespace Nonadditivity.QueryLaw
open Finset PhysicalSprinkling SprinkledMask MaskDerivative QueryAccounting Entropy
open scoped MatrixOrder Matrix ComplexOrder
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mask" => Fin m → Bool







theorem weight_pos (C : Mask → Finset (Fin m)) {l t : ℝ} (hl : l∈Set.Icc 0 1) (ht : t∈Set.Icc 0 1)
    (a : Row C) : 0≤weight C l t a := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply mul_nonneg <;> apply prod_nonneg <;> intro j _
  · cases a.1 j <;> simp [bit,hl.1,sub_nonneg.mpr hl.2]
  · cases a.2.1 j <;> simp [bit,ht.1,sub_nonneg.mpr ht.2]



end Nonadditivity.QueryLaw

end

/-! Normalized sampling of residual rows in a product of different good blocks. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open Affinity Entropy Channels PhysicalSprinkling MaskDerivative SprinkledMask QueryAccounting Finset
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- Averaging the two-factor bound keeps both expectations on the same law. -/
theorem sharp_query_jensen {ι : Type*} [Fintype ι]
    (w D δ err : ι → ℝ) {a q κ : ℝ} (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i=1)
    (point : ∀ i, Real.exp (-D i - a*δ i) - q ≤ κ*(1-err i)) :
    Real.exp (-(∑ i, w i*D i) - a*(∑ i, w i*δ i)) - q ≤ κ*(1-∑ i, w i*err i) := by
  have exp := convexOn_exp.map_sum_le (t:=univ) (p:=fun i => -D i - a*δ i) (w:=w)
    (fun i _ => hw i) mass (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul,mul_sub,mul_neg,sum_sub_distrib,sum_neg_distrib,
    mul_left_comm (w _) a,←mul_sum] at exp
  have total := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (point i) (hw i)
  simp only [mul_left_comm (w _) κ,←mul_sum,mul_sub,mul_one,sum_sub_distrib,←sum_mul,mass,one_mul] at total
  simpa only [mul_sub,mul_one] using (sub_le_sub_right exp q).trans total

variable {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin N → Bool





end Nonadditivity.DeterministicEntropy.Physical

end

/-! The finite shift estimate on the eligible coordinates of an arbitrary
completion, with the actual original tests, output states, and Born readout. -/

open Nonadditivity
open Nonadditivity.DeterministicEntropy
open Nonadditivity.DeterministicEntropy.Physical
open Affinity Entropy PhysicalSprinkling SprinkledMask QueryAccounting Finset
open scoped Classical Matrix MatrixOrder ComplexOrder

theorem solution {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p N d) (ρ : DensityMatrix d)
    (C : (Fin N → Bool) → Finset (Fin N)) (inc : ∀ b, sites b ⊆ C b)
    (L : (Fin N → Bool) → Fin N → Mat d) (err : (Fin N → Bool) → (Fin N → Bool) → Fin N → ℝ)
    (tests : ∀ b i, 0≤L b i ∧ L b i≤1 ∧
      (MaskAction.conditionalChannel (Function.update b i true) P.U).map (L b i)=L b i)
    (l t k : ℝ) (hl : l ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hN : 0<N)
    (c₀ : ℝ) (hc₀ : 0<c₀) (mq : 0<average C l t (fun _ _ _ => 1)) :
    let mask := fun b c => joinMask (bits (C b)) c
    let D := fun b c i => relativeEntropy (state P ρ (Function.update (mask b c) i true)) (state P ρ (mask b c))
    let raw := fun b _ i => 1-((state P ρ (Function.update b i true)).matrix*L b i).trace.re
    let count := average C l t (fun _ _ _ => 1)
    (∀ b c i, mask b c i=false → (k/(p:ℝ))*(1-err b c i) =
      (L b i*CFC.sqrt (state P ρ (mask b c)).matrix*L b i*CFC.sqrt (state P ρ (mask b c)).matrix).trace.re) →
    Real.exp (-Real.log 2*(average C l t D / count / Real.log 2) -
      2*Real.log (1+c₀)*(average C l t raw/count)) - (1+2*c₀)/c₀^2 ≤
        (k/(p:ℝ))*(1-average C l t err/count) := by
  intro mask D raw count born
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let q (a : QueryLaw.Row C) := QueryLaw.weight C l t a / (count/N)
  have norm (f : (Fin N → Bool) → (Fin N → Bool) → Fin N → ℝ) :
      ∑ a, q a*f a.1 a.2.1 a.2.2.val = average C l t f/count := by
    simp only [q,div_mul_eq_mul_div,←sum_div,QueryLaw.sum]
    field_simp [mq.ne',hN'.ne']
  have mass : ∑ a, q a=1 := by
    have h := norm (fun _ _ _ => 1)
    calc
      _ = count/count := by simpa only [mul_one] using h
      _ = 1 := div_self (show count≠0 from mq.ne')
  have old (b c i) : ((state P ρ (Function.update (mask b c) i true)).matrix*L b i).trace =
      ((state P ρ (Function.update b i true)).matrix*L b i).trace := by
    have subset (j : Fin N) (hj : Function.update b i true j = true) : Function.update (mask b c) i true j = true := by
      by_cases eq : j=i
      · subst j; simp
      · rw [Function.update_of_ne eq] at hj ⊢
        have member : j ∈ C b := inc b (by simp [sites,hj])
        simp only [mask,joinMask,bits, decide_eq_true member,Bool.true_or]
    have sup := SMFiniteShift.fixed_on_larger P _ _ subset (L b i) (tests b i).2.2
    exact (fixed_expectation P ρ _ _ sup).trans (fixed_expectation P ρ _ _ (tests b i).2.2).symm
  have point (a : QueryLaw.Row C) := by
    let i := a.2.2.val
    let b := a.1
    let c := a.2.1
    have bound := SMFiniteShift.effect_shift_penalty (state P ρ (Function.update (mask b c) i true))
      (state P ρ (mask b c)) (L b i) (MaskAffinity.adjacent_domination P.U _ _ _)
      (tests b i).1 (tests b i).2.1 c₀ hc₀
    rw [old,←born b c i a.2.2.property] at bound
    exact bound
  have main := sharp_query_jensen q (fun a => D a.1 a.2.1 a.2.2.val)
    (fun a => raw a.1 a.2.1 a.2.2.val) (fun a => err a.1 a.2.1 a.2.2.val)
    (a:=2*Real.log (1+c₀)) (q:=(1+2*c₀)/c₀^2)
    (κ:=k/(p:ℝ)) (fun a => div_nonneg (QueryLaw.weight_pos C hl ht a) (div_nonneg mq.le hN'.le)) mass (fun a => by
      convert point a using 3
      dsimp [D,raw]
      ring)
  rw [norm D,norm raw,norm err] at main
  rw [show -Real.log 2*(average C l t D/count/Real.log 2) = -(average C l t D/count) by field_simp]
  exact main
