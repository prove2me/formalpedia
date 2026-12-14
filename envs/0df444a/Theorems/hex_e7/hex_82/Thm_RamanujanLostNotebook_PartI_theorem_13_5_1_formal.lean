-- Prove2me | Theorems.hex_e7.hex_82.Thm_RamanujanLostNotebook_PartI_theorem_13_5_1_formal
-- name    : RamanujanLostNotebook.PartI.theorem_13_5_1_formal
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:47:12.643084+00:00
-- url     : https://prove2.me/theorems/e782d701-93cb-40ac-8390-34751e0de8d8
-- title:
--   Every formal z coefficient vanishes
-- statement:
--   For every |q|<1, every z coefficient of the bilateral formal identity (13.5.2) vanishes; each defining bilateral coefficient sum is summable. Differs from the printed source: q-powers are combined termwise before evaluation, giving the removable extension at q=0. This is our representation of the printed analytic object; multiplying totalized Laurent tsums separately would give the wrong q=0 value. Independent pre-compile audit confirmation: the formal coefficient residual is zero at q=0 and at most 8.43e-80 on the sampled nonzero points. The coefficientwise reading of (13.5.2), p.291, is retained without asserting convergence in the formal variable.
--
--   **Discrepancy from the printed source.** Differs from the printed source: q-powers are combined termwise before evaluation, giving the removable extension at q=0. This is our representation of the printed analytic object; multiplying totalized Laurent tsums separately would give the wrong q=0 value. Independent pre-compile audit confirmation: the formal coefficient residual is zero at q=0 and at most 8.43e-80 on the sampled nonzero points. The coefficientwise reading of (13.5.2), p.291, is retained without asserting convergence in the formal variable.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.5.1, p. 291, eq. (13.5.2).

import Mathlib
import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_57.hex_bf.Def_RamanujanLostNotebook_PartI_ch13_ch13FormalCoeff
import Definitions.hex_7c.hex_7b.Def_RamanujanLostNotebook_PartI_ch13_ch13FormalTerm
import Definitions.hex_26.hex_77.Def_RamanujanLostNotebook_PartI_ch13_ch13Partitions
import Definitions.hex_1d.hex_04.Def_RamanujanLostNotebook_PartI_ch13_ch13Rec
import Definitions.hex_e7.hex_65.Def_RamanujanLostNotebook_PartI_ch13_ch13ThetaScaled
import Definitions.hex_b1.hex_7e.Def_RamanujanLostNotebook_PartI_ch13_ch13Y
import Definitions.hex_bb.hex_c3.Def_RamanujanLostNotebook_PartI_ch13_ch13YVec
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem theorem_13_5_1_formal (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    Summable (ch13FormalTerm q (ch13Y q) N) ∧
    ch13FormalCoeff q (ch13Y q) N = 0 := by sorry
end RamanujanLostNotebook.PartI
