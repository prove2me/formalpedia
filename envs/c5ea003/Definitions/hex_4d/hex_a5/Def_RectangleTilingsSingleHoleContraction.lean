-- Prove2me | Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
-- name    : RectangleTilingsSingleHoleContraction
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:35:56.671072+00:00
-- url     : https://prove2.me/theorems/4da55d25-693d-5c06-8891-bb2b0a3e8b1e
-- title:
--   RectangleTilingsSingleHoleContraction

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
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Definitions.hex_b5.hex_c0.Def_RectangleTilingsExactStretching
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Compress the interior of one physical hole while preserving exterior gaps. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

structure SingleHoleContraction {d : ℕ} (M minimum : ℕ) (ambient physical : HalfOpenLatticeBox d) where
  base : HalfOpenLatticeBox d
  hole : HalfOpenLatticeBox d
  stretch : Fin d → ℤ → ℤ
  increasing : ∀ j, StrictMono (stretch j)
  admissible : ∀ j, AdmissibleChargeMesh M (stretch j)
  phase : ∀ j t, Int.ModEq (M : ℤ) (stretch j t) t
  ambient_exact : stretchedLatticeBox stretch base = ambient
  physical_exact : stretchedLatticeBox stretch hole = physical
  nested : hole.IsNestedIn base
  hole_width : ∀ j, (minimum : ℤ) ≤ hole.upper j - hole.lower j ∧
    hole.upper j - hole.lower j < ((minimum + M : ℕ) : ℤ)
  lower_gap : ∀ j, hole.lower j - base.lower j = physical.lower j - ambient.lower j
  upper_gap : ∀ j, base.upper j - hole.upper j = ambient.upper j - physical.upper j
  below : ∀ j t, t ≤ hole.lower j → stretch j t = t
  above : ∀ j t, hole.upper j ≤ t → stretch j t = t + physical.upper j - hole.upper j



end ContinuousRectangleTilings


