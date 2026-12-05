-- Prove2me | Definitions.hex_86.hex_32.Def_ListGeometry
-- name    : ListGeometry
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:16:56.089978+00:00
-- url     : https://prove2.me/theorems/86321406-2497-5d69-a846-6ed2904d8897
-- title:
--   List Geometry (ListGeometry)
-- statement:
--   List Geometry in the catalogue channel construction.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/tree/7e14d9a8d2f86991f0e60b56933a0c045f4c62ba/lean (Prove2Me coordinate transport, ListGeometry.lean).

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_30.hex_f0.Def_CapacityGap_OneShotReadout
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
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Nat.Log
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

noncomputable section
namespace Nonadditivity.CatalogueBridge
open ActualConsequences Operational Channels Finset
open scoped Matrix Classical Kronecker
variable {p k n h : ℕ} [Fact p.Prime]
variable {d e : Type} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype e] [DecidableEq e] [Nonempty e]

def combineU (U : (Fin k → ZMod p) → unitary (Matrix d d ℂ))
    (V : (Fin n → ZMod p) → unitary (Matrix e e ℂ)) (y : Fin (k+n) → ZMod p) :=
  let v := Nonadditivity.DeterministicCatalogue.splitVector (ZMod p) k n y
  BellTensor.tensorUnitary (U v.1) (V v.2)

 theorem flag_eq {ρ F : Type} (f : ρ → F) (x : Fin (k+n) → ρ) (b : Fin (k+n) → F) :
    f ∘ x = b ↔ (f ∘ ((Nonadditivity.DeterministicCatalogue.splitVector ρ k n x).1)) = (Nonadditivity.DeterministicCatalogue.splitVector F k n b).1 ∧
      (f ∘ ((Nonadditivity.DeterministicCatalogue.splitVector ρ k n x).2)) = (Nonadditivity.DeterministicCatalogue.splitVector F k n b).2 := by
  rw [← (Nonadditivity.DeterministicCatalogue.splitVector F k n).injective.eq_iff, Prod.ext_iff]
  rfl

theorem mask_split (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1)
    (U : (Fin k → ZMod p) → unitary (Matrix d d ℂ)) (V : (Fin n → ZMod p) → unitary (Matrix e e ℂ)) :
    Nonempty (DeterministicCatalogue.Relabel
      (FiniteQuantumChannel.ofKraus (Flagged.maskChannel l lo hi (combineU U V)))
      (tensorChannel (FiniteQuantumChannel.ofKraus (Flagged.maskChannel l lo hi U))
        (FiniteQuantumChannel.ofKraus (Flagged.maskChannel l lo hi V)))) := by
  let bits := Nonadditivity.DeterministicCatalogue.splitVector Bool k n
  let out := (bits.prodCongr (Equiv.refl (d × e))).trans (Equiv.prodProdProdComm _ _ _ _)
  refine ⟨⟨Equiv.refl _,out,Nonadditivity.DeterministicCatalogue.splitVector (Bool × ZMod p) k n,?_⟩⟩
  rintro x ⟨b,i,j⟩ ⟨i',j'⟩
  let x₁ := (Nonadditivity.DeterministicCatalogue.splitVector _ k n x).1
  let x₂ := (Nonadditivity.DeterministicCatalogue.splitVector _ k n x).2
  let b₁ := (bits b).1
  let b₂ := (bits b).2
  change (Flagged.maskChannel l lo hi (combineU U V)).kraus x (b,(i,j)) (i',j') =
    (Flagged.maskChannel l lo hi U).kraus x₁ (b₁,i) i' * (Flagged.maskChannel l lo hi V).kraus x₂ (b₂,j) j'
  simp only [Flagged.maskChannel, Flagged.independentChannel, TensorFlags.flagged_kraus]
  have flags : Prod.fst ∘ x = b ↔ Prod.fst ∘ x₁ = b₁ ∧ Prod.fst ∘ x₂ = b₂ := Nonadditivity.CatalogueBridge.flag_eq _ _ _
  let weight (q : Bool × ZMod p) : ℝ := (if q.1 then l else 1-l)/(p:ℝ)
  have mult : (∏ t, weight (x t)) = (∏ t, weight (x₁ t))*(∏ t, weight (x₂ t)) := Fin.prod_univ_add _
  have pos : ∀ q, 0 ≤ weight q := by
    intro q
    apply div_nonneg _ (Nat.cast_nonneg _)
    split <;> linarith
  simp only [flags]
  by_cases a : Prod.fst ∘ x₁=b₁ <;> by_cases b' : Prod.fst ∘ x₂=b₂ <;> simp only [a,b',and_self,
    and_false,false_and, if_true,if_false,zero_mul,mul_zero]
  let disp (q : Bool × ZMod p) := if q.1 then (0 : ZMod p) else q.2
  change ((Real.sqrt (∏ t, weight (x t)) : ℝ) : ℂ) *
      ((U (disp ∘ x₁) : Matrix d d ℂ) i i' * (V (disp ∘ x₂) : Matrix e e ℂ) j j') = _
  rw [mult, Real.sqrt_mul (prod_nonneg (fun _ _ => pos _)), Complex.ofReal_mul]
  ring

theorem dilation_split (hh : 0 < h)
    (U : (Fin k → ZMod p) → unitary (Matrix d d ℂ)) (V : (Fin n → ZMod p) → unitary (Matrix e e ℂ)) :
    Nonempty (DeterministicCatalogue.Relabel
      (FiniteQuantumChannel.ofKraus (Dilation.partner hh (combineU U V)))
      (tensorChannel (FiniteQuantumChannel.ofKraus (Dilation.partner hh U))
        (FiniteQuantumChannel.ofKraus (Dilation.partner hh V)))) := by
  let scales := Nonadditivity.DeterministicCatalogue.splitVector (ZMod p)ˣ k n
  let picks := Nonadditivity.DeterministicCatalogue.splitVector (Fin h) k n
  let out := (scales.prodCongr (Equiv.refl (d × e))).trans (Equiv.prodProdProdComm _ _ _ _)
  let env := (scales.prodCongr picks).trans (Equiv.prodProdProdComm _ _ _ _)
  refine ⟨⟨Equiv.refl _,out,env,?_⟩⟩
  rintro ⟨a,r⟩ ⟨b,i,j⟩ ⟨i',j'⟩
  let a₁ := (scales a).1
  let a₂ := (scales a).2
  let b₁ := (scales b).1
  let b₂ := (scales b).2
  let r₁ := (picks r).1
  let r₂ := (picks r).2
  change (Dilation.partner hh (combineU U V)).kraus (a,r) (b,(i,j)) (i',j') =
    (Dilation.partner hh U).kraus (a₁,r₁) (b₁,i) i' * (Dilation.partner hh V).kraus (a₂,r₂) (b₂,j) j'
  simp only [Dilation.partner,SubsetCapacity.pairChannel,TensorFlags.flagged_kraus]
  have flags : a=b ↔ a₁=b₁ ∧ a₂=b₂ := by rw [← scales.injective.eq_iff, Prod.ext_iff]
  let wt (s : ℕ) := ((Fintype.card ((Fin s → (ZMod p)ˣ) × (Fin s → Fin h)) : ℝ))⁻¹
  have mult : wt (k+n) = wt k * wt n := by
    simp only [wt, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_add, Nat.cast_mul, mul_inv_rev]
    ring
  simp only [flags]
  by_cases fa : a₁=b₁ <;> by_cases fb : a₂=b₂ <;> simp only [fa,fb,and_self,
    and_false,false_and, if_true,if_false,zero_mul,mul_zero]
  rw [← fa, ← fb]
  let A := (U (Dilation.word a₁ r₁) : Matrix d d ℂ) i i'
  let B := (V (Dilation.word a₂ r₂) : Matrix e e ℂ) j j'
  change (Real.sqrt (wt (k+n)) : ℂ) * (starRingEnd ℂ) (A * B) =
    ((Real.sqrt (wt k) : ℂ) * (starRingEnd ℂ) A) *
    ((Real.sqrt (wt n) : ℂ) * (starRingEnd ℂ) B)
  rw [mult, Real.sqrt_mul (by dsimp [wt]; positivity), Complex.ofReal_mul, map_mul]
  ring

open DeterministicCatalogue

def flatSpace {p : ℕ} [Fact p.Prime] : List (WeylBlock p) → Type
  | [] => Unit
  | a :: xs => Fin (p^(a.size/2)) × flatSpace xs

instance flatSpaceFinite (xs : List (WeylBlock p)) : Fintype (flatSpace xs) := by
  induction xs with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons a xs ih => letI := ih; exact inferInstanceAs (Fintype (_ × flatSpace xs))

instance flatSpaceDecidableEq (xs : List (WeylBlock p)) : DecidableEq (flatSpace xs) := by
  induction xs with
  | nil => exact inferInstanceAs (DecidableEq Unit)
  | cons a xs ih => letI := ih; exact inferInstanceAs (DecidableEq (_ × flatSpace xs))

instance flatSpaceNonempty (xs : List (WeylBlock p)) : Nonempty (flatSpace xs) := by
  induction xs with
  | nil => exact inferInstanceAs (Nonempty Unit)
  | cons a xs ih => letI := ih; exact inferInstanceAs (Nonempty (_ × flatSpace xs))

abbrev coordSize (xs : List (WeylBlock p)) := (xs.map WeylBlock.size).sum

def flatFamily (two : (2 : ZMod p) ≠ 0) :
    (xs : List (WeylBlock p)) → (Fin (coordSize xs) → ZMod p) →
      unitary (Matrix (flatSpace xs) (flatSpace xs) ℂ)
  | [], _ => 1
  | a :: xs, y => combineU (a.unitaryFamily two) (flatFamily two xs) y

 def emptyFun (α : Type) : (Fin 0 → α) ≃ Unit where
  toFun _ := ()
  invFun _ := Fin.elim0
  left_inv _ := funext (fun t => t.elim0)
  right_inv _ := rfl

 def emptyMask (two : (2 : ZMod p) ≠ 0) (l : ℝ) (lo : 0≤l) (hi : l≤1) :
    Relabel (.ofKraus (Flagged.maskChannel l lo hi (flatFamily two [])))
      (maskProduct [] two l lo hi) where
  i := Equiv.refl Unit
  o := ((Nonadditivity.CatalogueBridge.emptyFun Bool).prodCongr (Equiv.refl Unit)).trans (Equiv.uniqueProd Unit Unit)
  k := Nonadditivity.CatalogueBridge.emptyFun (Bool × ZMod p)
  entries x b i := by
    obtain ⟨b, i'⟩ := b; cases i; cases i'
    change (Flagged.maskChannel l lo hi (flatFamily two [])).kraus x (b,()) () = 1
    simp only [Flagged.maskChannel,Flagged.independentChannel,TensorFlags.flagged_kraus]
    have hb : Prod.fst ∘ x = b := funext (fun i : Fin 0 => i.elim0)
    rw [if_pos hb]
    simp [coordSize,flatFamily,flatSpace]
    change (1 : Matrix Unit Unit ℂ) () () = 1
    simp

 def emptyDilation (two : (2:ZMod p) ≠ 0) (hh : 0<Nat.sqrt p) :
    Relabel (.ofKraus (Dilation.partner hh (flatFamily two [])))
      (dilationProduct [] two) where
  i := Equiv.refl Unit
  o := ((Nonadditivity.CatalogueBridge.emptyFun (ZMod p)ˣ).prodCongr (Equiv.refl Unit)).trans (Equiv.uniqueProd Unit Unit)
  k := ((Nonadditivity.CatalogueBridge.emptyFun (ZMod p)ˣ).prodCongr (Nonadditivity.CatalogueBridge.emptyFun (Fin (Nat.sqrt p)))).trans (Equiv.uniqueProd Unit Unit)
  entries x b i := by
    obtain ⟨b,i'⟩ := b; cases i; cases i'
    change (Dilation.partner hh (flatFamily two [])).kraus x (b,()) () = 1
    simp only [Dilation.partner,SubsetCapacity.pairChannel,TensorFlags.flagged_kraus]
    have hb : x.1 = b := funext (fun i : Fin 0 => i.elim0)
    rw [if_pos hb]
    have hc : Fintype.card ((Fin 0 → (ZMod p)ˣ) × (Fin 0 → Fin p.sqrt)) = 1 := by
      exact (Fintype.card_congr (((Nonadditivity.CatalogueBridge.emptyFun (ZMod p)ˣ).prodCongr
        (Nonadditivity.CatalogueBridge.emptyFun (Fin (Nat.sqrt p)))).trans (Equiv.uniqueProd Unit Unit))).trans (by simp)
    simp [SubsetCapacity.prob,coordSize,flatFamily,flatSpace,BellOutput.conjugateUnitary]
    change (↑(Real.sqrt ↑(Fintype.card ((Fin 0 → (ZMod p)ˣ) × (Fin 0 → Fin p.sqrt)))) : ℂ)⁻¹ *
      (starRingEnd ℂ) ((1 : Matrix Unit Unit ℂ) () ()) = 1
    simp [hc]

def maskRelabel (two : (2 : ZMod p) ≠ 0) (l : ℝ) (lo : 0≤l) (hi : l≤1) :
    (xs : List (WeylBlock p)) → Relabel
      (.ofKraus (Flagged.maskChannel l lo hi (flatFamily two xs))) (maskProduct xs two l lo hi)
  | [] => Nonadditivity.CatalogueBridge.emptyMask two l lo hi
  | a :: xs => Nonadditivity.DeterministicCatalogue.Relabel.trans (Classical.choice (mask_split l lo hi (a.unitaryFamily two)
      (flatFamily two xs))) (Nonadditivity.DeterministicCatalogue.Relabel.prod (Nonadditivity.DeterministicCatalogue.Relabel.refl _) (maskRelabel two l lo hi xs))

def dilationRelabel (two : (2 : ZMod p) ≠ 0) :
    (xs : List (WeylBlock p)) → Relabel (.ofKraus
      (Dilation.partner (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos) (flatFamily two xs))) (dilationProduct xs two)
  | [] => Nonadditivity.CatalogueBridge.emptyDilation two _
  | a :: xs => Nonadditivity.DeterministicCatalogue.Relabel.trans (Classical.choice (dilation_split (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos)
      (a.unitaryFamily two) (flatFamily two xs))) (Nonadditivity.DeterministicCatalogue.Relabel.prod (Nonadditivity.DeterministicCatalogue.Relabel.refl _) (dilationRelabel two xs))



 def splitLinear (p k n : ℕ) [Fact p.Prime] :
    (Fin (k+n) → ZMod p) ≃ₗ[ZMod p] (Fin k → ZMod p) × (Fin n → ZMod p) where
  __ := Nonadditivity.DeterministicCatalogue.splitVector (ZMod p) k n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flatW (two : (2 : ZMod p) ≠ 0) :
    (xs : List (WeylBlock p)) → (Fin (coordSize xs) → ZMod p) →
      Matrix (flatSpace xs) (flatSpace xs) ℂ
  | [], _ => 1
  | a::xs, x => ((a.weyl two).W ((Nonadditivity.DeterministicCatalogue.splitVector _ a.size (coordSize xs) x).1)) ⊗ₖ
      (flatW two xs ((Nonadditivity.DeterministicCatalogue.splitVector _ a.size (coordSize xs) x).2))

def flatPair : (xs : List (WeylBlock p)) → (Fin (coordSize xs) → ZMod p) →
    (Fin (coordSize xs) → ZMod p) → ZMod p
  | [], _, _ => 0
  | a::xs, x, y =>
    let u := Nonadditivity.DeterministicCatalogue.splitVector _ a.size (coordSize xs) x
    let v := Nonadditivity.DeterministicCatalogue.splitVector _ a.size (coordSize xs) y
    a.bilinear u.1 v.1 + flatPair xs u.2 v.2

def flatDual : (xs : List (WeylBlock p)) →
    (Fin (coordSize xs) → ZMod p) ≃ₗ[ZMod p] (Fin (coordSize xs) → ZMod p)
  | [] => LinearEquiv.refl _ _
  | a::xs =>
    let e := Nonadditivity.CatalogueBridge.splitLinear p a.size (coordSize xs)
    e.trans (((DualMask.dual a.bilinear a.nondegenerate).prodCongr (flatDual xs)).trans e.symm)

theorem flatW_zero (two : (2 : ZMod p) ≠ 0) : ∀ xs : List (WeylBlock p),
    flatW two xs 0 = 1 := by
  intro xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (a.weyl two).W 0 ⊗ₖ flatW two xs 0 = 1
    rw [(a.weyl two).zero, ih, Matrix.one_kronecker_one]

theorem flatW_mul (two : (2 : ZMod p) ≠ 0) : ∀ (xs : List (WeylBlock p)) x y,
    flatW two xs x * flatW two xs y = ZMod.stdAddChar (flatPair xs x y / 2) • flatW two xs (x+y) := by
  intro xs; induction xs with
  | nil =>
    intro x y; simp [flatPair,flatW,AddChar.map_zero_eq_one]
  | cons a xs ih =>
    intro x y
    let e := Nonadditivity.CatalogueBridge.splitLinear p a.size (coordSize xs)
    let A := a.weyl two
    change (A.W (e x).1 ⊗ₖ flatW two xs (e x).2) * (A.W (e y).1 ⊗ₖ flatW two xs (e y).2) =
      ZMod.stdAddChar ((a.bilinear (e x).1 (e y).1 + flatPair xs (e x).2 (e y).2)/2) •
        (A.W ((e x).1+(e y).1) ⊗ₖ flatW two xs ((e x).2+(e y).2))
    rw [← Matrix.mul_kronecker_mul, A.mul, ih, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, add_div, AddChar.map_add_eq_mul]

theorem flatW_adj (two : (2 : ZMod p) ≠ 0) : ∀ (xs : List (WeylBlock p)) x,
    flatW two xs (-x) = (flatW two xs x)ᴴ := by
  intro xs; induction xs with
  | nil => intro x; simp [flatW]
  | cons a xs ih =>
    intro x
    let e := Nonadditivity.CatalogueBridge.splitLinear p a.size (coordSize xs)
    change (a.weyl two).W (-(e x).1) ⊗ₖ flatW two xs (-(e x).2) =
      ((a.weyl two).W (e x).1 ⊗ₖ flatW two xs (e x).2)ᴴ
    rw [(a.weyl two).adjoint, ih, Matrix.conjTranspose_kronecker]



theorem flatU_eq (two : (2 : ZMod p) ≠ 0) : ∀ (xs : List (WeylBlock p)) x,
    (flatFamily two xs x : Matrix (flatSpace xs) (flatSpace xs) ℂ) = flatW two xs (-(flatDual xs x)) := by
  intro xs; induction xs with
  | nil => intros; rfl
  | cons a xs ih =>
    intro x
    let e := Nonadditivity.CatalogueBridge.splitLinear p a.size (coordSize xs)
    change ((a.unitaryFamily two (e x).1 : Matrix _ _ ℂ) ⊗ₖ (flatFamily two xs (e x).2 : Matrix _ _ ℂ)) =
      (a.weyl two).W (e (-(flatDual (a::xs) x))).1 ⊗ₖ flatW two xs (e (-(flatDual (a::xs) x))).2
    have de : e (flatDual (a::xs) x) =
        (DualMask.dual a.bilinear a.nondegenerate (e x).1, flatDual xs (e x).2) :=
      e.apply_symm_apply _
    have neg : e (-flatDual (a::xs) x) = -(e (flatDual (a::xs) x)) := e.map_neg _
    rw [neg,de,ih]
    rfl







theorem flatW_trace (two : (2 : ZMod p) ≠ 0) : ∀ (xs : List (WeylBlock p)) x,
    (flatW two xs x).trace = if x=0 then (Fintype.card (flatSpace xs) : ℂ) else 0 := by
  intro xs; induction xs with
  | nil =>
    intro x
    have hx : x=0 := funext (fun i : Fin 0 => i.elim0)
    rw [if_pos hx, hx, flatW_zero, Matrix.trace_one]
  | cons a xs ih =>
    intro x
    by_cases hx : x=0
    · rw [if_pos hx,hx,flatW_zero,Matrix.trace_one]
    let e := Nonadditivity.CatalogueBridge.splitLinear p a.size (coordSize xs)
    change (((a.weyl two).W (e x).1) ⊗ₖ flatW two xs (e x).2).trace = _
    rw [if_neg hx,Matrix.trace_kronecker, (a.weyl two).trace, ih]
    by_cases h : (e x).1 = 0
    · have h' : (e x).2 ≠ 0 := by
        intro contra; apply hx; apply e.injective
        exact (show e x = 0 from Prod.ext h contra).trans (e.map_zero.symm)
      rw [if_neg h',mul_zero]
    · rw [if_neg h,zero_mul]


end Nonadditivity.CatalogueBridge


