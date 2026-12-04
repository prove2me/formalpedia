-- Prove2me | Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
-- name    : RectangleTilingsGroupedPhaseBudgets
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:54:38.098482+00:00
-- url     : https://prove2.me/theorems/3b1b35d4-237c-53a6-9225-3e5abd5e4af9
-- title:
--   RectangleTilingsGroupedPhaseBudgets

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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_22.hex_a5.Def_RectangleTilingsBoundaryRecoderChronology

/-! Explicit late budgets for grouped native rooms. The previously fixed
input gap and widths are retained; only coarse rooms, source-group guards
and the real phase duration grow after the global count. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000

namespace ContinuousRectangleTilings

structure GroupedPhaseBudget (M : ℕ+) (a K oldFat oldClear fat clear oldBound frameBound : ℕ) where
  packetGap : ℕ
  packetHeight : ℕ
  C : ℕ
  mesh : ℕ+
  packet_oldGap : oldClear ≤ packetGap
  packet_bulkGap : clear ≤ packetGap
  packet_depth : a * M + packetGap ≤ packetHeight
  packet_fits : packetHeight ≤ C
  coarse : 27 * fat < C
  old_fat : oldFat ≤ mesh
  packet_span : 2 * (a * M + packetGap) + 2 * packetGap + K * (a * M + M + packetGap) ≤ mesh
  old_fits : oldBound + oldClear ≤ mesh
  frame_fits : frameBound + 8 * C ≤ mesh
  mesh_periodic : (M : ℕ) ∣ (mesh : ℕ)

namespace GroupedPhaseBudget

variable {M : ℕ+} {a K oldFat oldClear fat clear oldBound frameBound : ℕ}











end GroupedPhaseBudget





end ContinuousRectangleTilings


