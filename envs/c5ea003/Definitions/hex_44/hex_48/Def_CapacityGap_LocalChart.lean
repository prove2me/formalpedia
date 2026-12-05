-- Prove2me | Definitions.hex_44.hex_48.Def_CapacityGap_LocalChart
-- name    : CapacityGap_LocalChart
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:11:25.273387+00:00
-- url     : https://prove2.me/theorems/44485385-2bb5-51ec-b6fa-9bc4561a5bd4
-- title:
--   The local tests on all tensor powers of a single finite symplectic chart
-- statement:
--   The local tests on all tensor powers of a single finite symplectic chart.
--
--   Count the supported flat coordinates on each tensor copy. Restrict a large mask to a selected tensor copy. Apply the one-use core completion independently on each tensor copy.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/LocalChart.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_fb.hex_da.Def_CapacityGap_CollisionAffinity
import Definitions.hex_47.hex_25.Def_CapacityGap_MaskWindow
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_19.hex_fb.Def_CapacityGap_ChartCore
import Definitions.hex_5a.hex_e9.Def_CapacityGap_PrincipalMinor
import Definitions.hex_5d.hex_ee.Def_CapacityGap_SchurRectangle
import Definitions.hex_f3.hex_26.Def_CapacityGap_SprinklingChart
import Definitions.hex_de.hex_96.Def_CapacityGap_UniformRadial
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Nonadditivity.CommonForm
end Nonadditivity.CommonForm

/-! The local tests on all tensor powers of a single finite symplectic chart. -/
noncomputable section
universe u
namespace Nonadditivity.LocalChart
open Entropy CoreTensor BlockCoordinates Filter
open scoped Matrix MatrixOrder ComplexOrder Topology Classical



/-- Count the supported flat coordinates on each tensor copy. -/
theorem count_blocks {n m : ℕ} (P : Fin (n*m) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ j : Fin n, (Finset.univ.filter (fun i : Fin m => P (finProdFinEquiv (j,i)))).card := by
  let f (i : Fin (n*m)) : ℕ := if P i then 1 else 0
  have eq : (∑ i, f i) = ∑ j : Fin n, ∑ i : Fin m, f (finProdFinEquiv (j,i)) := by
    rw [←finProdFinEquiv.sum_comp f,Fintype.sum_prod_type]
  simpa only [f,Finset.sum_boole,Nat.cast_id] using eq



variable {p g : ℕ} [Fact p.Prime] {d : Type u} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "chartDim" => (2*g^2)
local notation "V" => (Fin chartDim → ZMod p)



/-- Restrict a large mask to a selected tensor copy. -/
def sectionMask {n m : ℕ} (b : Fin (n*m) → Bool) (j : Fin n) (i : Fin m) : Bool := b (finProdFinEquiv (j,i))

/-- Apply the one-use core completion independently on each tensor copy. -/
def complete {n m : ℕ} (C : (Fin m → Bool) → Finset (Fin m)) (b : Fin (n*m) → Bool) : Finset (Fin (n*m)) :=
  Finset.univ.filter fun i => (finProdFinEquiv.symm i).2 ∈ C (sectionMask b (finProdFinEquiv.symm i).1)

theorem complete_mem {n m : ℕ} (C : (Fin m → Bool) → Finset (Fin m)) (b : Fin (n*m) → Bool)
    (j : Fin n) (i : Fin m) : finProdFinEquiv (j,i) ∈ complete C b ↔ i ∈ C (sectionMask b j) := by
  simp only [complete,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply]

theorem contains {n m : ℕ} {C : (Fin m → Bool) → Finset (Fin m)} (inc : ∀ b, Collision.trueSites b ⊆ C b)
    (b : Fin (n*m) → Bool) : Collision.trueSites b ⊆ complete C b := by
  intro x hx
  obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective x
  exact (complete_mem _ _ _ _).2 (inc _ (by simpa only [Collision.trueSites,Finset.mem_filter,Finset.mem_univ,true_and,sectionMask] using hx))

theorem complete_card {n m : ℕ} (C : (Fin m → Bool) → Finset (Fin m)) (b : Fin (n*m) → Bool) :
    (complete C b).card = ∑ j, (C (sectionMask b j)).card := by
  dsimp only [complete]
  rw [count_blocks]
  simp






/-- One selected finite chart carries its completions, physical Weyl
representation, and list recovery simultaneously at every blocklength. -/
structure Chart (p g : ℕ) [Fact p.Prime] where
  J : RandomForm.UpperPairs (Fin (2*g^2)) → ZMod p
  R : Submodule (ZMod p) (Fin (2*g^2) → ZMod p)
  two_ne_zero : (2:ZMod p) ≠ 0
  regular_form : (ChartCore.matrix J).toBilin'.Nondegenerate
  physical : Representation (ChartCore.matrix J).toBilin' R
  dimension : Fintype.card R = p^g^2
  C : (Fin (2*g^2) → Bool) → Finset (Fin (2*g^2))
  contains : ∀ b, Collision.trueSites b ⊆ C b
  core_regular : ∀ b, CoreCompletion.radical (ChartCore.matrix J).toBilin'
    (CoreCompletion.maskSpan (Pi.basisFun (ZMod p) (Fin (2*g^2))) (C b)) = ⊥
  cost : ∀ b, (C b).card < (Collision.trueSites b).card+2*g
  lists : ∀ a ∈ SchurRectangle.regular p (2*g^2),
    let X := SchurRectangle.scheme (ZMod p) a
    J ∉ ListRecovery.badOn X.row X.col X.disjoint X.correction X.threshold
      ⌈(p:ℝ)^((7:ℝ)/8)⌉₊ ⌈300*(p:ℝ)/Real.log (p:ℝ)⌉₊
  radius : ∀ (n : ℕ) (z : ℝ), 0 ≤ z → z ≤ 1 → ∀ ρ : Matrix (Fin n → R) (Fin n → R) ℂ,
    ρ.PosSemidef → ρ.trace=1 →
      (∑ v : Fin n → Fin (2*g^2) → ZMod p, (∏ j, z^(Finset.univ.filter (fun i => v j i ≠ 0)).card) *
        Complex.normSq (ρ * Moment.blockTensor (fun j => physical.W (v j))).trace) ≤
        Real.exp (UniformRadial.slack p g * ((2*g^2)*n:ℕ)) * (1+((p:ℝ)-1)*z^2)^(g^2*n)



namespace Chart

variable (A : Chart p g)










end Chart






structure Trial (A : Chart p g) where
  copies : ℕ
  state : DensityMatrix (Fin (copies+1) → A.R)
  full_rank : state.matrix.PosDef









end Nonadditivity.LocalChart


