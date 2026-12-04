-- Prove2me | Theorems.hex_08.hex_f6.Thm_ContinuousRectangleTilings_sourceWindowNear_degree_le_clearance
-- name    : ContinuousRectangleTilings.sourceWindowNear_degree_le_clearance
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T03:27:00.069543+00:00
-- url     : https://prove2.me/theorems/08f6f9fa-c011-5f52-a065-acb31e639ad2
-- title:
--   Bounding the number of nearby source-window conflicts
-- statement:
--   Let finitely many pairwise disjoint lattice boxes have positive normal widths and protected transverse baselines. For any one box the number of other boxes satisfying the specified source-window proximity condition at clearance $G$ is at most $2\max(G,0)$.
-- source:
--   Lean project Theorems/RectangleTilingsSourceWindowDegree.lean, lines 12–84.

import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A uniform source-window palette when a primitive normal side is short. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.sourceWindowNear_degree_le_clearance {d : ℕ} {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (B : ι → HalfOpenLatticeBox d) (normal : ι → Fin d) (baseline : ι → Site d)
    (G R : ℤ) (hR : 0 ≤ R)
    (hDisjoint : (I : Set ι).PairwiseDisjoint (fun p => (B p).cells))
    (hWidth : ∀ p ∈ I, (B p).lower (normal p) < (B p).upper (normal p))
    (hBaseline : ∀ p ∈ I, ∀ k ≠ normal p,
      (B p).lower k + R ≤ baseline p k ∧ baseline p k + R < (B p).upper k)
    (p : ι) (hp : p ∈ I) :
    (I.filter (fun q => q ≠ p ∧ sourceWindowNear G R B normal baseline p q)).card ≤ 2 * G.toNat := by sorry
