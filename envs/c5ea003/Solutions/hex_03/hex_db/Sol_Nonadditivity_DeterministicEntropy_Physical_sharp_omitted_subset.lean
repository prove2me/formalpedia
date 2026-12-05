-- Prove2me | solution 1 for Nonadditivity.DeterministicEntropy.Physical.sharp_omitted_subset
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:22:47.548909+00:00
-- url     : https://prove2.me/submissions/f860c266-898f-42d2-a6f9-ba2e5bc2f002

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_e1.hex_e4.Def_CapacityGap_QueryLaw
import Definitions.hex_4a.hex_42.Def_CapacityGap_SMFiniteOmittedLaw
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_14.hex_e9.Thm_Nonadditivity_QueryAccounting_thinning

namespace Nonadditivity.SMFiniteShift
end Nonadditivity.SMFiniteShift

/-! The entropy left in the completed core is bounded in nats by the same
near-contact deficit that forces the word entropy lower bound. -/
noncomputable section
namespace Nonadditivity.MemoryBudget
open MaskDerivative MaskCounts PhysicalSprinkling Finset
variable {N : ℕ}
local notation "Mask" => Fin N → Bool

theorem mean_le {f g : Mask → ℝ} {l : ℝ} (hl : l∈Set.Icc 0 1) (h : ∀ b, f b≤g b) :
    mean f l ≤ mean g l :=
  sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (prod_nonneg fun i _ => by
    cases b i <;> simp [bit,hl.1,sub_nonneg.mpr hl.2])





end Nonadditivity.MemoryBudget

end

/-! Normalized sampling of residual rows in a product of different good blocks. -/

open Nonadditivity
open Affinity Entropy Channels PhysicalSprinkling MaskDerivative SprinkledMask QueryAccounting Finset
open scoped Classical Matrix MatrixOrder ComplexOrder



variable {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin N → Bool

theorem solution (C : Mask → Finset (Fin N)) (inc : ∀ b, sites b ⊆ C b)
    {l t : ℝ} (hl : l ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hn : 0<N) (hl1 : l<1)
    (o : Mask → Fin N → ℝ) (ho : ∀ b i, 0≤o b i) :
    average C l t (fun b _ i => o b i)/(N:ℝ) ≤
      (1-l)*∑ j, SMFiniteBin.omittedWeight l j * o j.1 j.2 := by
  let f (b : Mask) := ∑ i, if b i then 0 else o b i
  let g (b : Mask) := ∑ i, if i∈C b then 0 else o b i
  have less (b) : g b ≤ f b := by
    apply sum_le_sum
    intro i _
    cases hb : b i
    · by_cases h : i ∈ C b <;> simp [h,ho]
    · have h : i∈C b := inc b (by simp [sites,hb])
      simp [h]
  have posg (b) : 0≤g b := sum_nonneg fun i _ => by split_ifs <;> simp [ho]
  have mg : 0 ≤ mean g l := sum_nonneg fun b _ => mul_nonneg
    (prod_nonneg fun i _ => by cases b i <;> simp [bit,hl.1,sub_nonneg.mpr hl.2]) (posg b)
  have bnd : (1-t)*mean g l ≤ mean f l :=
    (mul_le_of_le_one_left mg (by linarith only [ht.1])).trans (MemoryBudget.mean_le hl less)
  rw [thinning]
  change (1-t)*mean g l/N ≤ _
  apply (div_le_div_of_nonneg_right bnd (Nat.cast_nonneg _)).trans_eq
  have each (b : Mask) (i : Fin N) : SMFiniteBin.omittedWeight l (b,i)*o b i =
      Tilt.maskMass l b * (if b i then 0 else o b i)/(N*(1-l)) := by
    cases hi : b i <;> simp [SMFiniteBin.omittedWeight,hi,div_mul_eq_mul_div]
  rw [Fintype.sum_prod_type]
  simp only [each,←sum_div,←mul_sum]
  change mean f l / (N:ℝ) = (1-l)*(mean f l/((N:ℝ)*(1-l)))
  field_simp [(Nat.cast_pos.mpr hn : (0:ℝ)<N).ne',(sub_pos.mpr hl1).ne']
