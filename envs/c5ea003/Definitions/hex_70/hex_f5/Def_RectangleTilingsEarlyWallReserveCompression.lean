-- Prove2me | Definitions.hex_70.hex_f5.Def_RectangleTilingsEarlyWallReserveCompression
-- name    : RectangleTilingsEarlyWallReserveCompression
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:33:50.254192+00:00
-- url     : https://prove2.me/theorems/70f5fffc-b17c-5e72-a7a9-52fb7fdb0c1e
-- title:
--   RectangleTilingsEarlyWallReserveCompression

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_aa.hex_77.Def_RectangleTilingsFiniteCutCompression

/-! Reserve fixed period-wide wall strips before compressing the later interior chart. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings

namespace EarlyWallReserve

def restore (lo hi reserve : ℤ) (x : ℤ) : ℤ :=
  if x ≤ lo then x else if hi - 2 * reserve ≤ x then x + 2 * reserve else x + reserve

def shorten (lo hi reserve : ℤ) (x : ℤ) : ℤ :=
  if x ≤ lo then x else if hi ≤ x then x - 2 * reserve else x - reserve

def EligibleCut (lo hi reserve x : ℤ) : Prop :=
  x = lo ∨ x = hi ∨ (lo + reserve < x ∧ x < hi - reserve)

theorem restore_strictMono {lo hi reserve : ℤ} (hReserve : 0 ≤ reserve) : StrictMono (restore lo hi reserve) := by
  intro x y hxy
  unfold restore
  split_ifs <;> omega



theorem recover_of_eligible {lo hi reserve x : ℤ} (hRoom : lo + 2 * reserve < hi) (hReserve : 0 ≤ reserve)
    (hx : EligibleCut lo hi reserve x) : restore lo hi reserve (shorten lo hi reserve x) = x := by
  rcases hx with he | he | ⟨hl, hu⟩
  · subst x
    simp only [shorten, restore, le_refl, if_true]
  · subst x
    have h : ¬hi ≤ lo := by omega
    have hs : ¬hi - 2 * reserve ≤ lo := by omega
    simp only [shorten, restore, h, hs, le_refl, if_true, if_false, sub_add_cancel]
  · have h : ¬x ≤ lo := by omega
    have h' : ¬hi ≤ x := by omega
    have hs : ¬x - reserve ≤ lo := by omega
    have hs' : ¬hi - 2 * reserve ≤ x - reserve := by omega
    simp only [shorten, restore, h, h', hs, hs', if_false, sub_add_cancel]



theorem shortened_gap_interior {lo hi reserve x y : ℤ} (hReserve : 0 ≤ reserve)
    (hx : lo + reserve < x ∧ x < hi - reserve) (hy : lo + reserve < y ∧ y < hi - reserve) :
    shorten lo hi reserve y - shorten lo hi reserve x = y - x := by
  unfold shorten
  split_ifs <;> omega



end EarlyWallReserve

end ContinuousRectangleTilings


