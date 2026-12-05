-- Prove2me | solution 1 for Nonadditivity.SubsetCapacity.pair_holevo
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:40:22.027057+00:00
-- url     : https://prove2.me/submissions/a3f85a65-9c99-4663-b2c7-4fd98600daa2

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_99.hex_08.Def_CapacityGap_SubsetCapacity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_84.hex_12.Thm_Nonadditivity_FlagEntropy_entropy_of_flags
import Theorems.hex_85.hex_c6.Thm_Nonadditivity_FlagEntropy_range_holevo
import Definitions.hex_e7.hex_ca.Def_CapacityGap_Flagged

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/





/-!
# Concrete finite-dimensional channels

Channels are finite rectangular Kraus families satisfying the actual matrix
completeness equation. Positivity, trace preservation, ancilla positivity,
composition, tensor products and conjugate channels are proved from that data.
No abstract channel-property hypotheses are used to establish these facts.
-/

noncomputable section

namespace Nonadditivity.Channels

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix
open Nonadditivity.Entropy

variable {ι ο κ μ ν η : Type*}



namespace KrausChannel

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]












































































end KrausChannel

section Operations

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
variable [Fintype κ] [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype η]

namespace KrausChannel

















end KrausChannel
end Operations

end Nonadditivity.Channels

end

/-! The physical flagged list channel and its all-blocklength converse. -/
noncomputable section
namespace Nonadditivity.SubsetCapacity
open Entropy Channels RegularizedHolevo
open scoped Matrix ComplexOrder Classical

variable {p h N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]































theorem pair_entry {F Y : Type*} [Fintype F] [DecidableEq F] [Nonempty F] [Fintype Y] [Nonempty Y]
    (A : F → Y → unitary (Matrix d d ℂ)) (X : Matrix d d ℂ) (a b : F) (i j : d) :
    ((pairChannel A).map X) (a,i) (b,j) = if a=b then (Fintype.card F:ℂ)⁻¹ *
      ((KrausChannel.uniformUnitary (A a)).map X) i j else 0 := by
  rw [pairChannel,Flagged.channel_entry]
  split_ifs with eq
  · subst b
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · simp only [prob,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,Matrix.sum_apply,
        Matrix.smul_apply,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_inv,Complex.ofReal_natCast,
        Fintype.card_prod,Nat.cast_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      simp only [if_true,Complex.ofReal_mul,Complex.ofReal_natCast,mul_inv_rev,one_div]
      ring
    · intro c _ hca
      simp [hca]
    · simp
  · rfl















end Nonadditivity.SubsetCapacity

end

/-! The physical flagged list channel and its all-blocklength converse. -/

open Nonadditivity
open Nonadditivity.SubsetCapacity
open Entropy Channels RegularizedHolevo
open scoped Matrix ComplexOrder Classical

variable {p h N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]

theorem solution {F Y : Type*} [Fintype F] [DecidableEq F] [Nonempty F] [Fintype Y] [Nonempty Y]
    [Nonempty d] (A : F → Y → unitary (Matrix d d ℂ)) (R : ℝ)
    (bound : ∀ ρ : DensityMatrix d, (∑ f, (Real.log (Fintype.card d)-
      ((KrausChannel.uniformUnitary (A f)).output ρ).vonNeumann)/(Fintype.card F:ℝ)) ≤ R) :
    (pairChannel A).holevo ≤ R := by
  let w := prob F
  let T := pairChannel A
  let s := fun f ρ => (KrausChannel.uniformUnitary (A f)).output ρ
  have hw (f : F) : 0 ≤ w f := inv_nonneg.mpr (Nat.cast_nonneg _)
  have entropy (ρ : DensityMatrix d) : (T.output ρ).vonNeumann =
      shannon w+∑ f, w f*(s f ρ).vonNeumann := by
    apply FlagEntropy.entropy_of_flags w hw (prob_sum _) (fun f => s f ρ) (T.output ρ)
    · intro f i j
      simp only [T,s,KrausChannel.output_matrix,pair_entry,if_true,w,prob,Complex.ofReal_inv,Complex.ofReal_natCast]
    · intro f f' h i j
      simp only [KrausChannel.output_matrix,T,pair_entry,if_neg h]
  let hi := shannon w+Real.log (Fintype.card d)
  have avg (t : ℝ) : (∑ f : F, w f*t) = t := by rw [←Finset.sum_mul,prob_sum,one_mul]
  have raw := FlagEntropy.range_holevo T (hi-R) hi (fun ρ => by
    rw [entropy ρ]
    have lo : (∑ f,w f*(Real.log (Fintype.card d)-(s f ρ).vonNeumann)) ≤ R := by
      simpa only [w,prob,div_eq_inv_mul,s] using bound ρ
    simp only [mul_sub,Finset.sum_sub_distrib,avg] at lo
    have up := Finset.sum_le_sum (s:=Finset.univ) (fun f _ => mul_le_mul_of_nonneg_left
      (s f ρ).vonNeumann_le_log_dim (hw f))
    rw [avg] at up
    dsimp [hi]; constructor <;> linarith only [lo,up])
  linarith only [raw]
