-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.ordered_dilation_rate
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:42:32.466104+00:00
-- url     : https://prove2.me/submissions/3d8782b5-6161-4e54-a43b-d4e9551f790f

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_de.hex_eb.Def_CapacityGap_DeterministicChannelsDilationRate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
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
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fintype.Basic
import Theorems.hex_bc.hex_7a.Thm_Nonadditivity_DeterministicCatalogue_product_dilation_holevo

/-! Kraus basis permutations for ordered lists and their positive tensor powers. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational RegularizedHolevo

variable {I O K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype O] [DecidableEq O] [Nonempty O] [Fintype K] {n : ℕ}



private def joinBasis {A B : Type} (e : B ≃ (Fin n → A)) : A × B ≃ (Fin (n+1) → A) :=
  ((Equiv.refl A).prodCongr e).trans (Fin.consEquiv (fun _ : Fin (n+1) => A))

set_option backward.isDefEq.respectTransparency false in
private theorem consTable (C : Fin (n+1) → KrausChannel I O K) (T : FiniteQuantumChannel)
    (t : ProductTable T (fun j => C j.succ)) :
    Nonempty (ProductTable (tensorChannel (.ofKraus (C 0)) T) C) := by
  refine ⟨⟨joinBasis t.i, joinBasis t.o, joinBasis t.k, ?_⟩⟩
  rintro ⟨k,u⟩ ⟨a,v⟩ ⟨b,w⟩
  change (C 0).kraus k a b * T.channel.kraus u v w = _
  rw [t.entries, Fin.prod_univ_succ]
  congr 1

theorem table_list : ∀ {n : ℕ} (C : Fin n → KrausChannel I O K),
    Nonempty (ProductTable (channelProduct (List.ofFn (fun j => .ofKraus (C j)))) C)
  | 0, C => by
    rw [List.ofFn_zero]
    refine ⟨⟨Equiv.ofUnique Unit (Fin 0 → I), Equiv.ofUnique Unit (Fin 0 → O), Equiv.ofUnique Unit (Fin 0 → K), ?_⟩⟩
    intro u a b
    change (1 : Matrix Unit Unit ℂ) a b = _
    cases a; cases b; simp
  | _ + 1, C => by
    rw [List.ofFn_succ]
    exact consTable C _ (Classical.choice (table_list (fun j => C j.succ)))







end Nonadditivity.DeterministicCatalogue

end

/-! The dilation purity bound on the actual products of separate catalogue blocks. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational RegularizedHolevo PhysicalSprinkling
open scoped Matrix Kronecker Matrix.Norms.L2Operator
variable {p m n h : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]





private def compactTable (hh : 0 < h) (S : Fin n → System p m d) :
    ProductTable (.ofKraus (Dilation.partner hh (productSystem S).U))
      (fun j => Dilation.partner hh (S j).U) where
  i := Equiv.refl _
  o := Nonadditivity.DeterministicCatalogue.splitBasis _ _ n m
  k := Nonadditivity.DeterministicCatalogue.splitEnv _ _ n m
  entries u a y := by
    classical
    obtain ⟨A,r⟩ := u
    obtain ⟨C,x⟩ := a
    let F := ChartPresentation.reshape (ZMod p)ˣ n m
    let H := ChartPresentation.reshape (Fin h) n m
    let w := ((Fintype.card ((Fin m → (ZMod p)ˣ) × (Fin m → Fin h)) : ℝ))⁻¹
    have pw : ((Fintype.card ((Fin (n*m) → (ZMod p)ˣ) × (Fin (n*m) → Fin h)) : ℝ))⁻¹ =
        ∏ _ : Fin n, w := by
      rw [← Fintype.card_congr (Nonadditivity.DeterministicCatalogue.splitEnv (ZMod p)ˣ (Fin h) n m).symm]
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← inv_pow,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have wpos : 0 ≤ w := by dsimp [w]; positivity
    have block (j : Fin n) : BlockCoordinates.blocks n m (Dilation.word A r) j =
        Dilation.word (F A j) (H r j) := rfl
    change (Dilation.partner hh (productSystem S).U).kraus (A,r) (C,x) y =
      ∏ j, (Dilation.partner hh (S j).U).kraus ((F A) j,(H r) j) ((F C) j,x j) (y j)
    simp only [Dilation.partner, SubsetCapacity.pairChannel, TensorFlags.flagged_kraus,
      SubsetCapacity.prob, pw, Real.sqrt_prod _ (fun _ _ => wpos), Complex.ofReal_prod]
    by_cases e : A = C
    · subst C
      simp only [if_true]
      change (∏ _ : Fin n, (Real.sqrt w : ℂ)) *
          (starRingEnd ℂ) (∏ j, ((S j).U (BlockCoordinates.blocks n m (Dilation.word A r) j) :
          Matrix d d ℂ) (x j) (y j)) = _
      rw [map_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [block]
      rfl
    · have hj : ∃ j, F A j ≠ F C j := by
        by_contra! he
        exact e (F.injective (funext he))
      obtain ⟨j, hj⟩ := hj
      rw [if_neg e]
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)).symm



end Nonadditivity.DeterministicCatalogue

end

/-! The dilation purity bound on the actual products of separate catalogue blocks. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational RegularizedHolevo PhysicalSprinkling
open scoped Matrix Kronecker Matrix.Norms.L2Operator
variable {p m n h : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

theorem solution (S : Fin n → System p m d) (hh : 0 < h) (hhp : h ≤ p)
    (radius : ℝ) (r : ℕ) :
    let u := ((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ) - 1))
    let w := fun v : Fin m → ZMod p => u ^ (Finset.univ.filter (fun i => v i ≠ 0)).card
    let B := fun j => ∑ v, (w v : ℂ) • ((S j).W v ⊗ₖ ((S j).W v)ᴴ)
    (∀ j, (B j).IsHermitian) → (∀ j, ‖B j‖ ≤ Real.exp radius) →
      normalizedPowerHolevo (channelProduct
        (List.ofFn (fun j => .ofKraus (Dilation.partner hh (S j).U)))).channel r ≤
        (n : ℝ) * radius / Real.log 2 := by
  intro u w B herm good
  let T := channelProduct (List.ofFn (fun j => FiniteQuantumChannel.ofKraus
    (Dilation.partner hh (S j).U)))
  let S' (j : Fin ((r+1)*n)) := S (finProdFinEquiv.symm j).2
  let t := (Classical.choice (table_list (fun j => Dilation.partner hh (S j).U))).power r
  let c := compactTable hh S'
  have eq := (tableRelabel t c).chi_eq
  have ub := product_dilation_holevo S' hh hhp radius (fun j => herm _) (fun j => good _)
  change (blockChannel T r).chi = (Dilation.partner hh (productSystem S').U).holevoBits at eq
  change (blockChannel T r).chi / ((r+1 : ℕ) : ℝ) ≤ _
  rw [eq, KrausChannel.holevoBits_def]
  apply (div_le_iff₀ (by positivity)).2
  apply (div_le_iff₀ (Real.log_pos one_lt_two)).2
  apply ub.trans_eq
  push_cast
  field_simp [(Real.log_pos one_lt_two).ne']
