-- Prove2me | Theorems.hex_ef.hex_2a.Thm_RamanujanLostNotebook_PartI_theorem_13_9_3_locations
-- name    : RamanujanLostNotebook.PartI.theorem_13_9_3_locations
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:48.694116+00:00
-- url     : https://prove2.me/theorems/ef2aa527-173b-468d-929f-ae7a0fc3a5b9
-- title:
--   Partial-theta zero brackets and simplicity
-- statement:
--   Every index i≥1 has exactly one partial-theta zero in its parity interval, and the selected zero has nonzero derivative.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.9.3, p. 304.

import Mathlib
import Definitions.hex_cf.hex_9d.Def_RamanujanLostNotebook_PartI_ch13_ch13PHi
import Definitions.hex_bb.hex_c9.Def_RamanujanLostNotebook_PartI_ch13_ch13PLo
import Definitions.hex_65.hex_dc.Def_RamanujanLostNotebook_PartI_ch13_ch13Partial
import Definitions.hex_9a.hex_54.Def_RamanujanLostNotebook_PartI_ch13_ch13PartialRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn

namespace RamanujanLostNotebook.PartI
theorem theorem_13_9_3_locations (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (i : ℕ) (hi : 0 < i) :
    (∃! x : ℝ, ch13PLo q i < x ∧ x < ch13PHi q i ∧ ch13Partial (q : ℂ) (x : ℂ) = 0) ∧
    deriv (ch13Partial (q : ℂ)) (ch13PartialRoot q i : ℂ) ≠ 0 := by sorry
end RamanujanLostNotebook.PartI
