-- Prove2me | Theorems.hex_fb.hex_16.Thm_ContinuousRectangleTilings_BarCocycle_horizontal_rows_conjugate_powers
-- name    : ContinuousRectangleTilings.BarCocycle.horizontal_rows_conjugate_powers
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T03:34:20.570761+00:00
-- url     : https://prove2.me/theorems/fb167136-051e-5556-8d5c-07b25dae30f2
-- title:
--   Comparing the cocycle on two periodic rows
-- statement:
--   Suppose two planar bar rows with respective periods m and n occur as parallel rows in a single tiling. For some positive integer k the n k-th power of the first row's group element is conjugate to the m k-th power of the second.
-- source:
--   Lean project Theorems/RectangleTilingsRowComparison.lean, lines 49–130. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §3, two-axis obstruction (lines 121–130).

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.Data.ZMod.Basic
import Init
import Mathlib.Tactic.Group
import Mathlib.Data.Int.Init
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Definitions.hex_f6.hex_2d.Def_RectangleTilingsRowComparison
import Definitions.hex_f9.hex_eb.Def_RectangleTilingsPeriodicBarRow
import Definitions.hex_f7.hex_41.Def_RectangleTilingsGridCocycle
import Definitions.hex_19.hex_11.Def_RectangleTilingsBarPotential
import Definitions.hex_af.hex_94.Def_RectangleTilingsBarGroup
import Definitions.hex_c3.hex_0a.Def_RectangleTilingsBarCocycle
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

set_option autoImplicit false

section
namespace ContinuousRectangleTilings.BarCocycle
end ContinuousRectangleTilings.BarCocycle
open ContinuousRectangleTilings
open ContinuousRectangleTilings.BarCocycle

theorem ContinuousRectangleTilings.BarCocycle.horizontal_rows_conjugate_powers {p q : ℕ+}
    (x y z : TilingSpace (palette p q)) (m n height : ℕ)
    (hx : RowPeriodic x (m : ℤ)) (hy : RowPeriodic y (n : ℤ))
    (hbottom : ∀ i : ℤ, z.val (![i, 0] : Site 2) = x.val (![i, 0] : Site 2))
    (htop : ∀ i : ℤ, z.val (![i, (height : ℤ)] : Site 2) = y.val (![i, 0] : Site 2)) :
    ∃ k : ℕ, 0 < k ∧ ∃ a : BarFreeProduct (p : ℕ) (q : ℕ),
      ((barGridEdges x).potential (m : ℤ) 0) ^ (n * k) =
        a * ((barGridEdges y).potential (n : ℤ) 0) ^ (m * k) * a⁻¹ := by sorry
