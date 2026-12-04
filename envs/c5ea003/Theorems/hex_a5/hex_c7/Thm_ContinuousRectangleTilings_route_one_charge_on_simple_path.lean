-- Prove2me | Theorems.hex_a5.hex_c7.Thm_ContinuousRectangleTilings_route_one_charge_on_simple_path
-- name    : ContinuousRectangleTilings.route_one_charge_on_simple_path
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T03:06:12.091464+00:00
-- url     : https://prove2.me/theorems/a5c764ee-5946-5803-90cc-1579cd090d5b
-- title:
--   Routing one charge along a simple graph path
-- statement:
--   In a finite ordered graph, if a finish vertex is reachable from a start vertex, a charge from an abelian group can be assigned with signs to increasing ordered edges. Every nonzero edge carries that charge or its negative. At most two such edges meet each vertex, and the net inflow is the stated difference of endpoint charges.
-- source:
--   Lean project Theorems/RectangleTilingsOneChargePathRouting.lean, lines 16–153. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, face fragments and simultaneous placement (lines 177–192).

import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Init
import Definitions.hex_a9.hex_8d.Def_RectangleTilingsIncidenceRouting

/-! A single routed charge never requires more than two interfaces in
any cell. The length of the chosen path is unrestricted. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped BigOperators Classical

theorem ContinuousRectangleTilings.route_one_charge_on_simple_path {V A : Type*} [Fintype V] [LinearOrder V] [AddCommGroup A]
    (G : SimpleGraph V) (start finish : V) (reach : G.Reachable start finish) (q : A) :
    ∃ f : V → V → A,
      (∀ u v, f u v ≠ 0 → u < v ∧ G.Adj u v) ∧
      (∀ u v, f u v ≠ 0 → f u v = q ∨ f u v = -q) ∧
      (∀ v, ((Finset.univ : Finset (V × V)).filter
        (fun e => f e.1 e.2 ≠ 0 ∧ (v = e.1 ∨ v = e.2))).card ≤ 2) ∧
      (∀ v, (∑ u, f u v) - (∑ u, f v u) =
        (if v = finish then q else 0) - (if v = start then q else 0)) := by sorry
