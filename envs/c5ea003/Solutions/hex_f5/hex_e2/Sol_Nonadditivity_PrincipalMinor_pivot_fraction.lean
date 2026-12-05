-- Prove2me | solution 1 for Nonadditivity.PrincipalMinor.pivot_fraction
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:22:33.150074+00:00
-- url     : https://prove2.me/submissions/03f5d784-d402-4ab3-bc4b-66421a82f7f2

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
import Theorems.hex_b9.hex_3b.Thm_Nonadditivity_PrincipalMinor_unique_completion

/-! Uniform bounds on the nullities of all coordinate restrictions.
A pair of disjoint information sets within a single radical forces a unique
completion of their rectangular cross-block after the other entries are fixed. -/

open Nonadditivity
open Nonadditivity.PrincipalMinor

open Finset RandomForm ListRecovery ChartCore
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι]

theorem solution [Fintype K] {s : Finset ι} {a b : Finset s} (hab : Disjoint a b)
    (h₂ : (2:K) ≠ 0) :
    ((univ.filter (fun J : UpperPairs ι → K => HasPivots J s a b)).card : ℝ) /
      Fintype.card (UpperPairs ι → K) ≤ 1/(Fintype.card K : ℝ)^(a.card*b.card) := by
  classical
  let edges := rectangleEdges (Nonadditivity.PrincipalMinor.coord a) (Nonadditivity.PrincipalMinor.coord b) (Nonadditivity.PrincipalMinor.apart hab)
  let Extra := {e : UpperPairs ι // e ∉ Set.range edges} → K
  let forms := univ.filter (fun J : UpperPairs ι → K => HasPivots J s a b)
  let get (J : forms) : Extra := fun e => J.val e.val
  have inj : Function.Injective get := by
    intro J H he
    apply Subtype.ext
    exact unique_completion hab h₂ (mem_filter.mp J.property).2 (mem_filter.mp H.property).2
      (fun e he' => congrFun he ⟨e,he'⟩)
  have hcard : forms.card ≤ Fintype.card Extra := by simpa using Fintype.card_le_of_injective get inj
  have hdim : Fintype.card (UpperPairs ι → K) =
      Fintype.card K ^ (a.card*b.card) * Fintype.card Extra := by
    simpa [Extra] using Fintype.card_congr (coordinateSplit (A:=K) edges)
  letI : Nonempty Extra := ⟨fun _ => 0⟩
  have hE : (0:ℝ) < Fintype.card Extra := by exact_mod_cast Fintype.card_pos
  change (forms.card:ℝ) / _ ≤ _
  rw [hdim]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (Fintype.card Extra : ℝ) * (Fintype.card K : ℝ)^(a.card*b.card) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring
