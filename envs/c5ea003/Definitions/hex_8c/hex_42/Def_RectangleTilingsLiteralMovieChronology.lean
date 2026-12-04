-- Prove2me | Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
-- name    : RectangleTilingsLiteralMovieChronology
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:20:26.656584+00:00
-- url     : https://prove2.me/theorems/8c42b1e4-cb4a-5bf2-9b12-4df50081556d
-- title:
--   RectangleTilingsLiteralMovieChronology

import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_eb.hex_c0.Def_RectangleTilingsMovieCutGrid
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering

/-!
# Literal chronological cells of the actual movie cut grid

Increasing actual cut levels give a bounded finite chronology. Every
reserved event or collector interval is retained whole, and every cell
has its literal periodic height and adjacent physical endpoints.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

structure LiteralMovieChronology (start finish : ℤ) (M : ℕ+) where
  count : ℕ
  cut : ℕ → ℤ
  origin : cut 0 = start
  final : cut count = finish
  increasing : ∀ k < count, cut k < cut (k + 1)
  phase : ∀ k ≤ count, cut k ≡ start [ZMOD (M : ℤ)]

namespace LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)

def cell (k : ℕ) : EventInterval :=
  if hk : k < C.count then ⟨C.cut k, C.cut (k + 1), (C.increasing k hk).le⟩ else EventInterval.point finish

theorem cell_lower {k : ℕ} (hk : k < C.count) : (C.cell k).lower = C.cut k := by simp only [cell, dif_pos hk]

theorem cell_upper {k : ℕ} (hk : k < C.count) : (C.cell k).upper = C.cut (k + 1) := by simp only [cell, dif_pos hk]



theorem cell_width_dvd {k : ℕ} (hk : k < C.count) : (M : ℕ) ∣ (C.cell k).width := by
  apply Int.natCast_dvd_natCast.mp
  rw [EventInterval.width_cast, C.cell_lower hk, C.cell_upper hk]
  exact Int.modEq_iff_dvd.mp ((C.phase k (Nat.le_of_lt hk)).trans (C.phase (k + 1) (by omega)).symm)



theorem cut_eq_origin_add_widths {k : ℕ} (hk : k ≤ C.count) :
    C.cut k = start + (((Finset.range k).sum (fun j => (C.cell j).width) : ℕ) : ℤ) := by
  induction k with
  | zero => simpa only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero] using C.origin
  | succ k ih =>
    have hprev := ih (by omega)
    have hwidth := (C.cell k).width_cast
    rw [C.cell_lower (by omega), C.cell_upper (by omega)] at hwidth
    rw [Finset.sum_range_succ, Nat.cast_add]
    omega

theorem total_width : (((Finset.range C.count).sum (fun j => (C.cell j).width) : ℕ) : ℤ) = finish - start := by
  have h := C.cut_eq_origin_add_widths le_rfl
  rw [C.final] at h
  omega

theorem cut_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ C.count) : C.cut i ≤ C.cut j := by
  induction j generalizing i with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact le_rfl
  | succ j ih =>
    by_cases hi : i ≤ j
    · exact (ih hi (by omega)).trans (C.increasing j (by omega)).le
    · have he : i = j + 1 := by omega
      subst i
      exact le_rfl

theorem cell_bounds {k : ℕ} (hk : k < C.count) :
    start ≤ (C.cell k).lower ∧ (C.cell k).upper ≤ finish := by
  rw [C.cell_lower hk, C.cell_upper hk]
  exact ⟨C.origin.symm.le.trans (C.cut_mono (Nat.zero_le _) (by omega)),
    (C.cut_mono (by omega) le_rfl).trans C.final.le⟩







end LiteralMovieChronology







end ContinuousRectangleTilings


