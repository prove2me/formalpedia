-- Prove2me | Theorems.hex_b4.hex_4b.Thm_ContinuousRectangleTilings_exists_protected_sourceWindowPaletteOfClearance
-- name    : ContinuousRectangleTilings.exists_protected_sourceWindowPaletteOfClearance
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T03:35:37.743506+00:00
-- url     : https://prove2.me/theorems/b44b8a21-7495-54ca-879c-517f22ace9a1
-- title:
--   Pairwise protected source windows from a bounded clearance palette
-- statement:
--   A family of disjoint host primitives admits mutually clear source windows selected from a palette of twice the clearance plus one choices for each source. The normal interval is preserved, and the number of candidates is independent of the family size and normal lengths.
-- source:
--   Lean project Theorems/RectangleTilingsShortNormalSourceWindows.lean, lines 53–178. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A finite protected source palette for short positive normal intervals. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

variable {d : ℕ} {ι : Type*}

theorem ContinuousRectangleTilings.exists_protected_sourceWindowPaletteOfClearance [DecidableEq ι]
    (vertices : Finset ι) (B W : ι → HalfOpenLatticeBox d)
    (normal axis : ι → Fin d) (baseline : ι → Site d)
    (G R step size slack : ℤ)
    (hG : 0 ≤ G) (hsize : 0 ≤ size) (hslack : 0 ≤ slack)
    (hstep : 2 * (size + G + slack) < step)
    (hR : ((2 * G.toNat : ℕ) : ℤ) * step + size + G + 2 * slack ≤ R)
    (hdisj : (vertices : Set ι).PairwiseDisjoint (fun p => (B p).cells))
    (hPos : ∀ p ∈ vertices, (B p).lower (normal p) < (B p).upper (normal p))
    (hbaseline : ∀ p ∈ vertices, ∀ k ≠ normal p,
      (B p).lower k + R ≤ baseline p k ∧ baseline p k + R < (B p).upper k)
    (haxis : ∀ p ∈ vertices, axis p ≠ normal p)
    (hnormal : ∀ p ∈ vertices,
      (B p).lower (normal p) ≤ (W p).lower (normal p) ∧
      (W p).upper (normal p) ≤ (B p).upper (normal p))
    (henvelope : ∀ p ∈ vertices, ∀ k ≠ normal p,
      baseline p k - slack ≤ (W p).lower k ∧
      (W p).upper k ≤ baseline p k + size + slack ∧
      (W p).upper k - (W p).lower k ≤ size) :
    ∃ choice : ι → Fin (2 * G.toNat + 1),
      (∀ p ∈ vertices, sourceWindowProtected G (normal p) (B p)
        (sourceWindowCandidateN (W p) (axis p) step (choice p))) ∧
      (∀ p ∈ vertices, ∀ q ∈ vertices, p ≠ q → sourceWindowsClear G
        (sourceWindowCandidateN (W p) (axis p) step (choice p))
        (sourceWindowCandidateN (W q) (axis q) step (choice q))) := by sorry
