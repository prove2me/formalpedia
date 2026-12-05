-- Prove2me | solution 1 for Nonadditivity.DeterministicEntropy.Physical.fourier_record
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:56:08.282537+00:00
-- url     : https://prove2.me/submissions/e55deab2-6bf8-402c-a2c2-848a28af101d

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_92.hex_51.Def_CapacityGap_DeterministicEntropyPhysical
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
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
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fintype.Basic
import Theorems.hex_5a.hex_e2.Thm_Nonadditivity_BlockGeometry_mem_retained
import Theorems.hex_77.hex_92.Thm_Nonadditivity_BlockGeometry_sup_lift
import Theorems.hex_8c.hex_83.Thm_Nonadditivity_DeterministicEntropy_Geometry_block_update
import Theorems.hex_93.hex_ea.Thm_Nonadditivity_MaskWords_retained_split
import Theorems.hex_c0.hex_66.Thm_Nonadditivity_MaskWords_split
import Theorems.hex_a0.hex_60.Thm_Nonadditivity_PhysicalQueries_common
import Theorems.hex_d3.hex_6b.Thm_Nonadditivity_SchurRectangle_corrected_eq

/-! Coordinate subspaces, annihilators and completed cores for repeated uses of a fixed form. -/
noncomputable section
namespace Nonadditivity.BlockGeometry
open Finset BlockCoordinates
open scoped Classical Matrix
variable {p n m : ℕ} [Fact p.Prime]
local notation "E" => Fin m → ZMod p
local notation "F" => Fin (n*m) → ZMod p























theorem retained (b : Fin n → Fin m → Bool) :
    DualMask.retained (p:=p) (join b) = lift (fun j => DualMask.retained (b j)) := by
  ext x
  rw [mem_lift,mem_retained]
  simp_rw [mem_retained]
  constructor
  · intro h j i hi
    exact h (finProdFinEquiv (j,i)) (by simpa [join] using hi)
  · intro h k hk
    obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective k
    exact h j i (by simpa [join] using hk)

end Nonadditivity.BlockGeometry

end

/-! An explicit principal Schur complement, indexed by independent upper entries. -/
noncomputable section
namespace Nonadditivity.SchurRectangle

open Finset ListRecovery RandomForm ChartCore

variable {K ι R A S : Type*} [Field K] [LinearOrder ι] [Fintype ι]
  [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

















/-- The broadcast correction in the four-color scheme evaluates to the
full Schur complement of the realized form on those same three sets. -/
theorem scheme_correct {m : ℕ} (a : Fin m → Fin 4) (J : UpperPairs (Fin m) → K) :
    correctedRectangle (scheme K a).row (scheme K a).col (scheme K a).disjoint (scheme K a).correction J =
    schur (Nonadditivity.SchurRectangle.enumerate a 2) (Nonadditivity.SchurRectangle.enumerate a 1) (Nonadditivity.SchurRectangle.enumerate a 0) J :=
  corrected_eq _ _ _ _ (Nonadditivity.SchurRectangle.enumerate_apart a (by decide)) (Nonadditivity.SchurRectangle.enumerate_apart a (by decide)) _





end Nonadditivity.SchurRectangle

end

/-! The geometric residual pairing in core tensor coordinates is the tested Schur complement. -/
noncomputable section
namespace Nonadditivity.SchurProjection
open Finset ChartCore RandomForm
open scoped Matrix Classical
variable {K I S Q A : Type*} [Field K] [Fintype I] [LinearOrder I]
  [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]


















omit [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A] in
/-- The bilinear pairing of orthogonally projected query and added coordinates
is exactly the matrix appearing in the list-recovery theorem. -/
theorem residual_pairing (J : UpperPairs I → K) (core : S ↪ I)
    (hi : IsUnit ((matrix J).submatrix core core).det) (row : Q ↪ I) (col : A ↪ I) (i : Q) (j : A) :
    (matrix J).toBilin' (projected J core (row i)) (projected J core (col j)) =
    SchurRectangle.schur row col core J i j := by
  have hh : (matrix J).toBilin' (projected J core (row i)) (projected J core (col j)) =
      (matrix J).toBilin' (Pi.single (row i) 1) (projected J core (col j)) := by
    conv_lhs => rw [projected]
    simp [map_sum,core_zero J core hi]
  rw [hh,Nonadditivity.SchurProjection.entry]
  simp only [SchurRectangle.schur,Matrix.mul_assoc,Matrix.sub_apply,Matrix.submatrix_apply,Matrix.mul_apply,coefficients,id_eq]

end Nonadditivity.SchurProjection

end

/-! The physical Fourier labels are exactly words in the list-recovery matrix domain. -/
noncomputable section
namespace Nonadditivity.ChartWords
open Finset RandomForm SchurProjection
open scoped Matrix Classical
variable {K I S A Q : Type*} [Field K] [Fintype I] [LinearOrder I]
  [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]











/-- The scalar commutator tested by query i is exactly the i-th output of
the same Schur linear map on the list-recovery word x. -/
theorem test (J : UpperPairs I → K) (core : S ↪ I) (row : Q ↪ I) (col : A ↪ I)
    (hi : IsUnit ((ChartCore.matrix J).submatrix core core).det) (i : Q) (x : A → K) :
    (ChartCore.matrix J).toBilin' (projected J core (row i)) (encode J core col x) =
      (SchurRectangle.schur row col core J).toLin' x i := by
  simp [encode, map_sum,residual_pairing J core hi row col,Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct,mul_comm]

end Nonadditivity.ChartWords

end

/-! The core, Fourier words and fresh queries use exactly the coordinates of the list-recovery event. -/
noncomputable section
namespace Nonadditivity.ColorGeometry
open Finset RandomForm SchurProjection SchurRectangle PhysicalSprinkling RegularMasks
open scoped Classical Matrix
variable {p m n : ℕ} [Fact p.Prime]













theorem retained_core (b c : Fin m → Bool) :
    DualMask.retained (p:=p) b = coreSpan (coords (color b c) 0) := by
  rw [span,core_positions]; rfl

theorem enlarged_positions (b c : Fin m → Bool) (i : Fin m) :
    SprinkledMask.joinMask b c i=true ↔ i ∈ Set.range (coords (color b c) 0) ∨ i ∈ Set.range (coords (color b c) 1) := by
  rw [range_coords,range_coords]
  cases h : b i <;> cases h' : c i <;> simp [SprinkledMask.joinMask,positions,color,h,h']

theorem corrected (a : Fin m → Fin 4) (J : UpperPairs (Fin m) → ZMod p) :
    let X := scheme (ZMod p) a
    ListRecovery.correctedRectangle X.row X.col X.disjoint X.correction J =
      schur (coords a 2) (coords a 1) (coords a 0) J := scheme_correct a J



end Nonadditivity.ColorGeometry

end

/-! The residual-register labels coincide with the classical Schur words and fresh queries. -/
noncomputable section
namespace Nonadditivity.ResidualWords
open Finset RandomForm SchurProjection ChartWords
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I S A Q : Type*} [Fintype I] [LinearOrder I]
  [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
variable (J : UpperPairs I → ZMod p) (core : S ↪ I) (col : A ↪ I)
  (disjoint : ∀ s a, core s≠col a) (hi : IsUnit ((ChartCore.matrix J).submatrix core core).det)







omit [DecidableEq A] in
theorem fresh (i : I) (hcore : ∀ s, i≠core s) (hcol : ∀ a, i≠col a) :
    query J core hi i ∉ MaskWords.support J core col := by
  intro hz
  obtain ⟨x,hx⟩ := hz
  have h := congrFun hx i
  change (∑ j, x j • projected J core (col j)) i = projected J core i i at h
  have zero (j : A) : projected J core (col j) i=0 := by
    simp [projected,Finset.sum_apply,hcore,hcol]
  have one : projected J core i i=1 := by simp [projected,Finset.sum_apply,hcore]
  simp [Finset.sum_apply,zero,one] at h

end Nonadditivity.ResidualWords

end

/-! Completed cores and Schur queries for a direct sum of different forms.
In the Fourier label, a row of block j reads only the word of block j. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Geometry
open Finset BlockCoordinates BlockGeometry
open scoped Classical Matrix
variable {p n m : ℕ} [Fact p.Prime]
local notation "E" => Fin m → ZMod p
local notation "F" => Fin (n*m) → ZMod p















theorem completed (B : Fin n → LinearMap.BilinForm (ZMod p) E) (S : Fin n → Submodule (ZMod p) E)
    (hs : ∀ i, CoreCompletion.radical (B i) (S i)=⊥) :
    CoreCompletion.radical (form B) (lift S)=⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hx,ho⟩
  apply (blocks (p:=p) n m).injective
  rw [map_zero]
  funext i
  have hh : blocks n m x i ∈ CoreCompletion.radical (B i) (S i) :=
    ⟨(mem_lift S x).mp hx i,fun y hy => (pair_right B i y x).symm.trans (ho _ (single_mem S i hy))⟩
  rwa [hs i] at hh

open RandomForm SchurProjection ChartWords
open scoped Classical Matrix
section Schur
variable {S A : Fin n → Type*}
    [∀ i,Fintype (S i)] [∀ i,DecidableEq (S i)] [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)]
variable (J : Fin n → UpperPairs (Fin m) → ZMod p) (core : ∀ i,S i ↪ Fin m) (col : ∀ i,A i ↪ Fin m)
    (hd : ∀ i s a, core i s≠col i a)
    (hi : ∀ i, IsUnit ((ChartCore.matrix (J i)).submatrix (core i) (core i)).det)










include hi in
omit [∀ i, DecidableEq (A i)] in
theorem support_map :
    (support J core col).map ((manyForm (n:=n) J).orthogonal (coreSpace core)).subtype=rangeSpace J core col := by
  apply le_antisymm
  · rintro _ ⟨w,hw,rfl⟩; exact hw
  · intro x hx
    exact ⟨⟨x,range_le J core col hi hx⟩,hx,rfl⟩





/-- The residual commutator evaluates the Schur row of the actual local form. -/
theorem test (j : Fin n) {Q : Type*} [Fintype Q] [DecidableEq Q] (row : Q ↪ Fin m)
    (i : Q) (x : ∀ j,A j → ZMod p) :
    ((manyForm (n:=n) J).restrict ((manyForm (n:=n) J).orthogonal (coreSpace core)))
      (query J core hi j (row i)) (words J core col hd hi x).val =
      (SchurRectangle.schur row (col j) (core j) (J j)).toLin' (x j) i := by
  change form (oneForm J) (single j _) ((blocks n m).symm _) = _
  rw [pair_left,LinearEquiv.apply_symm_apply]
  exact ChartWords.test (J j) (core j) row (col j) (hi j) i (x j)

omit [∀ i, DecidableEq (A i)] in
theorem fresh (j : Fin n) (i : Fin m) (hS : ∀ s, i≠core j s) (hA : ∀ a, i≠col j a) :
    query J core hi j i ∉ support J core col := by
  intro h
  have hz := (mem_lift _ _).mp h j
  change blocks n m (single j (projected (J j) (core j) i)) j ∈ _ at hz
  simp only [single,LinearEquiv.apply_symm_apply,Pi.single_eq_same] at hz
  exact ResidualWords.fresh (J j) (core j) (col j) (hi j) i hS hA hz

include hi in
theorem retained (b : Fin n → Fin m → Bool)
    (hb : ∀ j i, b j i=true ↔ i∈Set.range (core j) ∨ i∈Set.range (col j)) :
    DualMask.retained (p:=p) (join b) = CoreMaskTwirl.total (manyForm (n:=n) J) (coreSpace core) (support J core col) := by
  unfold CoreMaskTwirl.total
  rw [support_map J core col hi,BlockGeometry.retained,sup_lift]
  congr 1
  funext i
  rw [MaskWords.retained_split (core i) (col i) (b i) (hb i),MaskWords.split (J i) (core i) (col i)]


end Schur

open ChartCore SchurProjection RandomForm
variable {S : Fin n → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]




end Nonadditivity.DeterministicEntropy.Geometry

end

/-! The Fourier record on a list of physical forms, with its own completion
and Schur commutation matrix in each local block. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open Finset RandomForm PhysicalSprinkling BlockGeometry BlockCoordinates ColorGeometry LocalChart
open scoped Classical Matrix
variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
local notation "Mask" => Fin (n*m) → Bool






theorem core_at (b : Mask) (j : Fin n) (i : Fin m) :
    coreMask A b (finProdFinEquiv (j,i))=localMask A b j i := by
  simp [coreMask,join]

theorem core_eq (b c : Mask) :
    DualMask.retained (p:=p) (coreMask A b) = Geometry.coreSpace (idx A b c 0) := by
  rw [coreMask,BlockGeometry.retained]
  congr 1
  funext j
  exact ColorGeometry.retained_core (localMask A b j) (sectionMask c j)



theorem completed (b c : Mask) :
    CoreCompletion.radical (Geometry.manyForm (n:=n) (fun i => (A i).J)) (Geometry.coreSpace (idx A b c 0))=⊥ :=
  Geometry.completed _ _ (local_core A b c)





/-- Every enlarged physical mask equals the completed core plus the retained tuple of words. -/
theorem enlarged (b c : Mask) :
    DualMask.retained (p:=p) (SprinkledMask.joinMask (coreMask A b) c) =
    CoreMaskTwirl.total (Geometry.manyForm (n:=n) (fun i => (A i).J)) (Geometry.coreSpace (idx A b c 0))
      (Geometry.support (fun i => (A i).J) (idx A b c 0) (idx A b c 1)) := by
  let z (j : Fin n) := SprinkledMask.joinMask (localMask A b j) (sectionMask c j)
  have he : SprinkledMask.joinMask (coreMask A b) c = join z := by
    funext k
    obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective k
    change (coreMask A b (finProdFinEquiv (j,i)) || c (finProdFinEquiv (j,i))) =
      z (finProdFinEquiv.symm (finProdFinEquiv (j,i))).1 _
    rw [core_at,Equiv.symm_apply_apply]
    rfl
  rw [he]
  exact Geometry.retained (fun i => (A i).J) _ _ (invertible A b c) z (fun j => enlarged_positions _ _)




/-- The one-block query of the selected finite chart acts on its own word by exactly
the rectangle used in the list event, even on entangled many-block inputs. -/
theorem test (b c : Mask) (j : Fin n) (i) (x : ∀ j,Fin (SchurRectangle.positions (color A b c j) 1).card → ZMod p) :
    let B := Geometry.manyForm (n:=n) (fun i => (A i).J)
    let Y := SchurRectangle.scheme (ZMod p) (color A b c j)
    (B.restrict (B.orthogonal (Geometry.coreSpace (idx A b c 0)))) (query A b c j i) (words A b c x).val =
      (ListRecovery.correctedRectangle Y.row Y.col Y.disjoint Y.correction (A j).J).toLin' (x j) i := by
  dsimp only
  rw [ColorGeometry.corrected]
  exact Geometry.test (fun i => (A i).J) _ _ (disjoint A b c) (invertible A b c) j _ i x

theorem fresh (b c : Mask) (j : Fin n) (i) :
    query A b c j i ∉ Geometry.support (fun i => (A i).J) (idx A b c 0) (idx A b c 1) :=
  Geometry.fresh (fun i => (A i).J) _ _ (invertible A b c) _ _ (away _ (by decide : (2:Fin 4)≠0) i) (away _ (by decide : (2:Fin 4)≠1) i)

section Word
open SchurRectangle
variable (b c : Fin (n*m) → Bool)











theorem physical (j : Fin n) (i : Fin (q A b c j)) (w : W A b c) :
    let B := Geometry.manyForm (n:=n) (fun i => (A i).J)
    (B.restrict (B.orthogonal (Geometry.coreSpace (idx A b c 0)))) (query A b c j i) w.val =
      parity A b c j i (coordinate A b c j w) := by
  have h := test A b c j i ((words A b c).symm w)
  dsimp only at h
  rw [LinearEquiv.apply_symm_apply,ColorGeometry.corrected] at h
  exact h

end Word
open QIT Entropy Channels SprinkledMask FourierRecord
open scoped MatrixOrder ComplexOrder


namespace Record
variable {A : Fin n → RecoveryFrame p m} {b c : Fin (n*m) → Bool} (R : Record A b c)








end Record



theorem row_outside (b c : Mask) (j : Fin n) (i : Fin (q A b c j)) :
    coreMask A b (rowIndex A b c j i) = false := by
  have h := ColorGeometry.color_at (color A b c j) 2 i
  change (if localMask A b j (idx A b c 2 j i) then 0 else if LocalChart.sectionMask c j (idx A b c 2 j i) then 1 else 2:Fin 4)=2 at h
  rw [rowIndex,core_at]
  cases e : localMask A b j (idx A b c 2 j i) <;> simp_all

theorem index_of_outside (b c : Mask) (k : Fin (n*m)) (h : joinMask (coreMask A b) c k=false) :
    ∃ j : Fin n, ∃ i : Fin (q A b c j), rowIndex A b c j i = k := by
  obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective k
  have he : color A b c j l=2 := by
    simp only [joinMask,core_at] at h
    cases h₁ : localMask A b j l <;> cases h₂ : c (finProdFinEquiv (j,l)) <;>
      simp_all [color,RegularMasks.color,LocalChart.sectionMask]
  have hr : l ∈ Set.range (idx A b c 2 j) := by
    rw [show Set.range (idx A b c 2 j) = (SchurRectangle.positions (color A b c j) 2 : Set (Fin m)) from ColorGeometry.range_coords _ _]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
  obtain ⟨i,hi⟩ := hr
  exact ⟨j,i,by rw [rowIndex,hi]⟩

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]




variable (Y : CoreTensor.Representation (F A) d)






end Nonadditivity.DeterministicEntropy.Physical

end

/-! The Fourier record on a list of physical forms, with its own completion
and Schur commutation matrix in each local block. -/

open Nonadditivity
open Nonadditivity.DeterministicEntropy
open Nonadditivity.DeterministicEntropy.Physical
open Finset RandomForm PhysicalSprinkling BlockGeometry BlockCoordinates ColorGeometry LocalChart
open scoped Classical Matrix
variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
local notation "Mask" => Fin (n*m) → Bool



























section Word
open SchurRectangle
variable (b c : Fin (n*m) → Bool)













end Word
open QIT Entropy Channels SprinkledMask FourierRecord
open scoped MatrixOrder ComplexOrder


namespace Nonadditivity.DeterministicEntropy.Physical.Record
variable {A : Fin n → RecoveryFrame p m} {b c : Fin (n*m) → Bool} (R : Record A b c)








end Nonadditivity.DeterministicEntropy.Physical.Record







variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]




variable (Y : CoreTensor.Representation (F A) d)

set_option maxHeartbeats 1200000 in

theorem solution (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card (Fin (n*m) → ZMod p)=Fintype.card d*Fintype.card d)
    (ρ : DensityMatrix d) (b c : Mask)
    (P : Fin (n*m) → CMatrix d) (k : ℝ) (hk : 0 < k)
    (tests : ∀ i, coreMask A b i=false → 0≤P i ∧ P i≤1 ∧
      (MaskAction.conditionalChannel (Function.update (coreMask A b) i true) (noise A Y)).map (P i)=P i ∧
      (MaskAction.conditionalChannel (coreMask A b) (noise A Y)).map (P i)≤k • 1) :
    let f := fun mask : Mask => Real.log (Fintype.card d)-(output A Y ρ mask).vonNeumann
    let base := coreMask A b
    let mask := joinMask base c
    let z := output A Y ρ mask
    ∃ R : Record A b c,
      f mask - f base ≤ shannon R.prob ∧
      R.information ≤ (sites base).card * Real.log p - 2*f base ∧
      (∀ j i y, 0 ≤ R.effect j i y ∧ R.effect j i y ≤ 1) ∧
      (∀ j i, ∑ y, R.effect j i y ≤ ((p:ℝ)*k) • 1) ∧
      (∀ j i, R.error j i = residualRejection z (P (rowIndex A b c j i)) k) ∧
      ∀ i, mask i=false →
        ((output A Y ρ (Function.update mask i true)).matrix * P i).trace =
        ((output A Y ρ (Function.update base i true)).matrix * P i).trace := by
  intro f base mask z
  let F := F A
  let S := Geometry.coreSpace (p:=p) (idx A b c 0)
  let U := W A b c
  obtain ⟨r, s, _, _, make⟩ := PhysicalQueries.common F (alternating A) (nonsingular A)
    h₂ Y hd base S (core_eq A b c) (completed A b c)
  obtain ⟨C, hμ, hgain, hmem, chooseTests⟩ := make ρ mask U (enlarged A b c)
  let I := Σ j, Fin (q A b c j)
  let v (e : I) := query A b c e.1 e.2
  let loc (e : I) := rowIndex A b c e.1 e.2
  have prop (e : I) := tests (loc e) (row_outside A b c e.1 e.2)
  have ln (e : I) : DualMask.retained (Function.update base (loc e) true) =
      CoreMaskTwirl.total F S (Submodule.span (ZMod p) {v e}) := by
    have hb : DualMask.retained (p:=p) base = CoreMaskTwirl.total F S ⊥ := by
      simpa [CoreMaskTwirl.total] using core_eq A b c
    simpa only [bot_sup_eq] using Geometry.block_update (fun i => (A i).J) (idx A b c 0) (invertible A b c) base ⊥ hb e.1 (idx A b c 2 e.1 e.2)
  have en (e : I) := Geometry.block_update (fun i => (A i).J) (idx A b c 0) (invertible A b c) mask U
    (enlarged A b c) e.1 (idx A b c 2 e.1 e.2)
  obtain ⟨E, effect, pack, hit⟩ := chooseTests I loc v (fun e => fresh A b c e.1 e.2)
    (fun e => P (loc e)) k hk (fun e => ⟨(prop e).1,(prop e).2.1⟩)
    (fun e => (prop e).2.2.2) (fun e => (prop e).2.2.1) ln en
  let R : Record A b c := ⟨r,C,hμ,fun j i => E ⟨j,i⟩⟩
  refine ⟨R, ?_, hmem, fun j i => effect ⟨j,i⟩, fun j i => pack ⟨j,i⟩, ?_, ?_⟩
  · change _ - _ - (_ - _) ≤ _
    change (output A Y ρ base).vonNeumann - (output A Y ρ mask).vonNeumann ≤ shannon R.prob at hgain
    linarith only [hgain]
  · intro j i
    have hh := (hit ⟨j,i⟩).2
    change k * (∑ w, R.prob w * ((R.density w).matrix * R.effect j i
      ((F.restrict (F.orthogonal S)) (v ⟨j,i⟩) w.val)).trace.re) =
      (P (loc ⟨j,i⟩)*CFC.sqrt z.matrix*P (loc ⟨j,i⟩)*CFC.sqrt z.matrix).trace.re at hh
    simp_rw [show ∀ w : U, (F.restrict (F.orthogonal S)) (v ⟨j,i⟩) w.val =
      parity A b c j i (coordinate A b c j w) from physical A b c j i] at hh
    rw [Record.error,residualRejection,←hh]
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,show ∑ w, R.prob w = 1 from R.unitMass]
    field_simp
  · intro i hi
    obtain ⟨j,i,rfl⟩ := index_of_outside A b c i hi
    exact (hit ⟨j,i⟩).1
