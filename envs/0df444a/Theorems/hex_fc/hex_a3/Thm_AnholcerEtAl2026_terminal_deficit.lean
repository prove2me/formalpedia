-- Prove2me | Theorems.hex_fc.hex_a3.Thm_AnholcerEtAl2026_terminal_deficit
-- name    : AnholcerEtAl2026.terminal_deficit
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:28:27.138151+00:00
-- url     : https://prove2.me/theorems/fca36d54-92af-5fc4-8230-2c259fe3bc23
-- title:
--   Theorem 6.5: terminal deficit
-- statement:
--   For $n\ge3$ and a universal word for $K_n$ of length $m>n$, if $y$ has the largest count and $z$ the largest count among the others, then $m-b_y-b_z\le2n-1$.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Theorem 6.5

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem terminal_deficit {n : ℕ} (hn : 3 ≤ n) (w : List (Fin n)) (hw : Universal ⊤ w)
    (hm : n < w.length) (y z : Fin n) (hyz : y ≠ z) (hy : ∀ x, w.count x ≤ w.count y)
    (hz : ∀ x, x ≠ y → w.count x ≤ w.count z) :
    w.length - w.count y - w.count z ≤ 2 * n - 1 := by sorry

end AnholcerEtAl2026
