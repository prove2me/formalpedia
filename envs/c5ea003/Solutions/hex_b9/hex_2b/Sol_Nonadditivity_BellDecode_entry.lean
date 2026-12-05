-- Prove2me | solution 1 for Nonadditivity.BellDecode.entry
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:03:23.902626+00:00
-- url     : https://prove2.me/submissions/0f079f9d-d644-4530-a8c5-b851dbf28ae3

import Definitions.hex_8f.hex_6d.Def_CapacityGap_BellDecode
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Holevo information of flagged additive Bell readouts

In a common readout basis, the flag and displaced Bell label form a classical
pair. The proof takes the entropy of the actual output density matrices and
constructs the uniform input ensemble in the supremum defining Holevo information.
All logarithms in this module are natural. -/

noncomputable section

open scoped Matrix BigOperators Kronecker

namespace Nonadditivity.BellReadout

open Entropy Channels StateEnsembles



/-- A classical mixture of projectors onto the columns of a unitary is
diagonal in that unitary basis, with the mixing law as its eigenvalues. -/
theorem projector_mixture {I : Type*} [Fintype I] [DecidableEq I]
    (U : unitary (Matrix I I ℂ)) (p : I → ℝ) :
    (∑ a, (p a : ℂ) • Matrix.vecMulVec (fun i => (U : Matrix I I ℂ) i a)
      (star (fun i => (U : Matrix I I ℂ) i a))) =
    (U : Matrix I I ℂ) * Matrix.diagonal (fun a => (p a : ℂ)) * (star U : Matrix I I ℂ) := by
  ext i j : 1
  rw [Matrix.mul_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec,
    Pi.star_apply, Matrix.of_apply, Matrix.mul_diagonal, Matrix.star_apply]
  apply Finset.sum_congr rfl
  intro k _
  ring







variable {G F d K : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  [Fintype F] [DecidableEq F] [Nonempty F] [Fintype d] [DecidableEq d] [Fintype K]



section DisplacementNoise

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [AddCommGroup A]







end DisplacementNoise


section Masks

variable {m p h : ℕ} [NeZero p]









end Masks

end Nonadditivity.BellReadout

end

/-! Diagonalization of every physical flagged Bell output in one fixed unitary basis. -/

open Nonadditivity
open Nonadditivity.BellDecode
open Finset Entropy Channels BellColumns
open scoped Classical Matrix Kronecker
variable {d G F : Type*} [Fintype d] [Nonempty d] [Fintype G] [DecidableEq G]
  [Fintype F] [DecidableEq F] (W : G → Matrix d d ℂ)
  (orth : ∀ a b, ((W a)ᴴ*W b).trace=if a=b then (Fintype.card d:ℂ) else 0) (e : (d×d) ≃ G)

theorem solution (w : F×G → ℝ) (s t : F) (x y : G) :
    ((basis (F:=F) W orth e : Matrix (F×G) (F×G) ℂ)*Matrix.diagonal (fun z => (w z:ℂ))*
      (star (basis (F:=F) W orth e) : Matrix (F×G) (F×G) ℂ)) (s,x) (t,y) =
      if s=t then ∑ u, (w (s,u):ℂ)*projector W u (e.symm x) (e.symm y) else 0 := by
  rw [←BellReadout.projector_mixture]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type,Matrix.vecMulVec,Pi.star_apply,
    basis,BellTensor.tensorUnitary,show ((1:unitary (Matrix F F ℂ)):Matrix F F ℂ)=1 from rfl,Matrix.kronecker_apply,Matrix.one_apply,decoder,Matrix.of_apply]
  by_cases eq : s=t
  · subst t
    rw [if_pos rfl,sum_eq_single s]
    · simp [projector,Matrix.vecMulVec]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  · rw [if_neg eq]
    apply sum_eq_zero
    intro k _
    by_cases h : s=k
    · subst k; simp [Ne.symm eq]
    · simp [h]
