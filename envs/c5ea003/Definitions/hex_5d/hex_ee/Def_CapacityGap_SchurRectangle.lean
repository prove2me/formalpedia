-- Prove2me | Definitions.hex_5d.hex_ee.Def_CapacityGap_SchurRectangle
-- name    : CapacityGap_SchurRectangle
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:55:47.921674+00:00
-- url     : https://prove2.me/theorems/5deea619-69db-5518-8afc-07cc49821d96
-- title:
--   An explicit principal Schur complement, indexed by independent upper entries
-- statement:
--   An explicit principal Schur complement, indexed by independent upper entries.
--
--   The full query-by-added rectangle after projection off the core. The correction can be formed entirely using the entries outside the query-by-added block. Four colors encode the core, added, query, and unused coordinates.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SchurRectangle.lean

import Definitions.hex_ce.hex_5c.Def_CapacityGap_AlternatingMatrix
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
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! An explicit principal Schur complement, indexed by independent upper entries. -/
noncomputable section
namespace Nonadditivity.SchurRectangle

open Finset ListRecovery RandomForm ChartCore

variable {K ι R A S : Type*} [Field K] [LinearOrder ι] [Fintype ι]
  [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

/-- The full query-by-added rectangle after projection off the core. -/
def schur (row : R ↪ ι) (col : A ↪ ι) (core : S ↪ ι) (J : UpperPairs ι → K) : Matrix R A K :=
  (matrix J).submatrix row col -
    (matrix J).submatrix row core * ((matrix J).submatrix core core)⁻¹ * (matrix J).submatrix core col

/-- The correction can be formed entirely using the entries outside the query-by-added block. -/
def correction (row : R ↪ ι) (col : A ↪ ι) (core : S ↪ ι) (h : ∀ i j, row i ≠ col j)
    (o : {e // e ∉ Set.range (rectangleEdges row col h)} → K) : Matrix R A K := by
  classical
  let H (e : UpperPairs ι) := if he : e ∉ Set.range (rectangleEdges row col h) then o ⟨e,he⟩ else 0
  exact -((matrix H).submatrix row core * ((matrix H).submatrix core core)⁻¹ * (matrix H).submatrix core col)





/-- Four colors encode the core, added, query, and unused coordinates. -/
def positions {m : ℕ} (a : Fin m → Fin 4) (c : Fin 4) : Finset (Fin m) :=
  univ.filter fun i => a i=c

 def enumerate {m : ℕ} (a : Fin m → Fin 4) (c : Fin 4) :
    Fin (positions a c).card ↪ Fin m := ((positions a c).orderEmbOfFin rfl).toEmbedding

 theorem enumerate_apart {m : ℕ} (a : Fin m → Fin 4) {c d : Fin 4} (h : c≠d)
    (i : Fin (positions a c).card) (j : Fin (positions a d).card) :
    Nonadditivity.SchurRectangle.enumerate a c i ≠ Nonadditivity.SchurRectangle.enumerate a d j := by
  intro he
  have hc := (mem_filter.mp ((positions a c).orderEmbOfFin_mem rfl i)).2
  have hd := (mem_filter.mp ((positions a d).orderEmbOfFin_mem rfl j)).2
  change a (Nonadditivity.SchurRectangle.enumerate a c i) = c at hc
  change a (Nonadditivity.SchurRectangle.enumerate a d j) = d at hd
  exact h (hc.symm.trans ((congrArg a he).trans hd))

/-- The tested list-recovery assignment for the actual Schur complement,
with the exact ceiling of the agreement threshold. -/
def scheme (K : Type*) [Field K] {m : ℕ} (a : Fin m → Fin 4) : Assignment K m where
  queries := (positions a 2).card
  added := (positions a 1).card
  threshold := ⌈(9:ℝ)/100*(positions a 2).card⌉₊
  row := Nonadditivity.SchurRectangle.enumerate a 2
  col := Nonadditivity.SchurRectangle.enumerate a 1
  disjoint := Nonadditivity.SchurRectangle.enumerate_apart a (by decide : (2:Fin 4) ≠ 1)
  correction := correction (Nonadditivity.SchurRectangle.enumerate a 2) (Nonadditivity.SchurRectangle.enumerate a 1) (Nonadditivity.SchurRectangle.enumerate a 0) (Nonadditivity.SchurRectangle.enumerate_apart a (by decide))



/-- The full set of colorings obeying the row and column bounds. -/
def regular (p m : ℕ) : Finset (Fin m → Fin 4) := by
  classical
  exact univ.filter fun a => (48:ℝ)/100*m ≤ (positions a 2).card ∧
    ((positions a 1).card:ℝ)*Real.log (p:ℝ) ≤ (78:ℝ)/10*m



end Nonadditivity.SchurRectangle


