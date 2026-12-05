-- Prove2me | solution 1 for Nonadditivity.SchurRectangle.corrected_eq
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:27:06.28186+00:00
-- url     : https://prove2.me/submissions/fd210d51-efc7-44b1-babf-dcba2d302b0e

import Definitions.hex_5d.hex_ee.Def_CapacityGap_SchurRectangle
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! An explicit principal Schur complement, indexed by independent upper entries. -/
noncomputable section
namespace Nonadditivity.SchurRectangle

open Finset ListRecovery RandomForm ChartCore

variable {K ι R A S : Type*} [Field K] [LinearOrder ι] [Fintype ι]
  [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]





omit [Fintype ι] [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] in
private theorem outside (row : R ↪ ι) (col : A ↪ ι) (core : S ↪ ι) (h : ∀ i j, row i ≠ col j)
    (hr : ∀ i j, core i ≠ row j) (hc : ∀ i j, core i ≠ col j)
    (i : S) (e : UpperPairs ι) (he : e.val.1 = core i ∨ e.val.2 = core i) :
    e ∉ Set.range (rectangleEdges row col h) := by
  rintro ⟨⟨r,c⟩,rfl⟩
  dsimp [rectangleEdges] at he
  split_ifs at he with hrc
  · rcases he with he|he
    · exact hr i r he.symm
    · exact hc i c he.symm
  · rcases he with he|he
    · exact hc i c he.symm
    · exact hr i r he.symm

















end Nonadditivity.SchurRectangle

end

/-! An explicit principal Schur complement, indexed by independent upper entries. -/

open Nonadditivity
open Nonadditivity.SchurRectangle

open Finset ListRecovery RandomForm ChartCore

variable {K ι R A S : Type*} [Field K] [LinearOrder ι] [Fintype ι]
  [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

omit [Fintype ι] [DecidableEq R] [DecidableEq A] in

theorem solution (row : R ↪ ι) (col : A ↪ ι) (core : S ↪ ι) (h : ∀ i j, row i ≠ col j)
    (hr : ∀ i j, core i ≠ row j) (hc : ∀ i j, core i ≠ col j) (J : UpperPairs ι → K) :
    correctedRectangle row col h (correction row col core h) J = schur row col core J := by
  classical
  let E := Set.range (rectangleEdges row col h)
  let H (e : UpperPairs ι) := if e ∉ E then J e else 0
  have same (i j : ι) (w : ∃ v, i = core v ∨ j = core v) : matrix H i j = matrix J i j := by
    rcases w with ⟨v,hv⟩
    rcases lt_trichotomy i j with hij|hij|hij
    · have he := outside row col core h hr hc v ⟨(i,j),hij⟩ hv
      change ⟨(i,j),hij⟩ ∉ E at he
      simp only [matrix,dif_pos hij,H,if_pos he]
    · simp [matrix,hij]
    · have he := outside row col core h hr hc v ⟨(j,i),hij⟩ hv.symm
      change ⟨(j,i),hij⟩ ∉ E at he
      simp only [matrix,dif_neg hij.not_gt,dif_pos hij,H,if_pos he]
  have hrc : (matrix H).submatrix row core = (matrix J).submatrix row core :=
    Matrix.ext fun _ j => same _ _ ⟨j,Or.inr rfl⟩
  have hcc : (matrix H).submatrix core core = (matrix J).submatrix core core :=
    Matrix.ext fun i _ => same _ _ ⟨i,Or.inl rfl⟩
  have hca : (matrix H).submatrix core col = (matrix J).submatrix core col :=
    Matrix.ext fun i _ => same _ _ ⟨i,Or.inl rfl⟩
  ext i j
  change (if row i < col j then J (rectangleEdges row col h (i,j))
      else -J (rectangleEdges row col h (i,j))) + _ = _
  have he : correction row col core h (fun e => J e.val) =
      -((matrix H).submatrix row core * ((matrix H).submatrix core core)⁻¹ * (matrix H).submatrix core col) := by
    rfl
  rw [he,hrc,hcc,hca]
  by_cases hh : row i < col j
  · simp [rectangleEdges,schur,hh,matrix,sub_eq_add_neg]
  · have hh' := lt_of_le_of_ne (le_of_not_gt hh) (h i j).symm
    simp [rectangleEdges,schur,hh,hh',matrix,sub_eq_add_neg]
