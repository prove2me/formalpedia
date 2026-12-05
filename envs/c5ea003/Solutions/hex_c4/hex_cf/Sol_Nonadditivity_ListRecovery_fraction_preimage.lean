-- Prove2me | solution 1 for Nonadditivity.ListRecovery.fraction_preimage
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:18:26.04337+00:00
-- url     : https://prove2.me/submissions/718d968b-6c97-4019-8243-f8fabe674a12

import Definitions.hex_17.hex_52.Def_CapacityGap_ListRecovery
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
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! List recovery for the uniform linear rectangle appearing after Schur
complementation of an alternating form. All counts are finite. -/

open Nonadditivity
open Nonadditivity.ListRecovery

open Finset

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
variable [Fintype V]

theorem solution {A Y : Type*} [AddGroup A] [AddGroup Y]
    [Fintype A] [Fintype Y] [DecidableEq Y] (f : A →+ Y) (hf : Function.Surjective f)
    (E : Finset Y) :
    ((univ.filter (fun a => f a ∈ E)).card : ℝ) / Fintype.card A =
      (E.card : ℝ) / Fintype.card Y := by
  classical
  let c := (univ.filter (fun a => f a = 0)).card
  have hfib (y : Y) : (univ.filter (fun a => f a = y)).card = c :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf 0)
  have count (T : Finset Y) : (univ.filter (fun a => f a ∈ T)).card = T.card*c := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    simp [hfib]
  have total : Fintype.card A = Fintype.card Y * c := by simpa using count univ
  have hc : 0 < c := by
    have hh : 0 < Fintype.card A := Fintype.card_pos
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at total
  rw [count, total]
  push_cast
  field_simp
