-- Prove2me | Theorems.hex_dd.hex_e8.Thm_RamanujanLostNotebook_PartI_entry_3_2_4
-- name    : RamanujanLostNotebook.PartI.entry_3_2_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:18:54.045388+00:00
-- url     : https://prove2.me/theorems/dde82571-1638-4970-856e-b775027103c0
-- title:
--   Differential equation for the reciprocal normalized fraction
-- statement:
--   (a;q)_∞=∏_{k≥0}(1-a q^k); eulerF(q)=(q;q)_∞, the book’s f(-q); ch03RRF(q) is the limit of the finite convergents of 1/(1+q/(1+q²/(1+…))); ch03RRC(q)=1/ch03RRF(q). For parameters (q : ℂ) (hq : ‖q‖ < 1). Then 5 * q * deriv ch03RRC q = (1 - eulerF q ^ 5 / eulerF (q ^ 5)) * ch03RRC q. The conclusion also asserts all displayed denominator nonvanishing and the required series, products and continued fractions converge.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.4, p. 87.

import Mathlib
import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_a3.hex_46.Def_RamanujanLostNotebook_PartI_ch03_ch03RRC
import Definitions.hex_9c.hex_bb.Def_RamanujanLostNotebook_PartI_ch03_ch03RRConverges
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_3_2_4 (q : ℂ) (hq : ‖q‖ < 1) :
    (DifferentiableAt ℂ ch03RRC q) ∧
    (ch03RRF q ≠ 0) ∧
    (ch03RRConverges q) ∧
    ((eulerF (q ^ 5)) ≠ 0) ∧
    (Multipliable (fun k : ℕ => 1 - q * q ^ k)) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 5) * (q ^ 5) ^ k)) ∧
    (5 * q * deriv ch03RRC q = (1 - eulerF q ^ 5 / eulerF (q ^ 5)) * ch03RRC q) := by sorry
end RamanujanLostNotebook.PartI
