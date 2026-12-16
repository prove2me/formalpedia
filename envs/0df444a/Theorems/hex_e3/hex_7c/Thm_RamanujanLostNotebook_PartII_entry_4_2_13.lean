-- Prove2me | Theorems.hex_e3.hex_7c.Thm_RamanujanLostNotebook_PartII_entry_4_2_13
-- name    : RamanujanLostNotebook.PartII.entry_4_2_13
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:41:48.647709+00:00
-- url     : https://prove2.me/theorems/e37cb008-6bcd-420b-9a33-185467c48718
-- title:
--   General theta over negative phi
-- statement:
--   For all complex q with |q|<1. Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k); thetaPhi(z)=∑_{j∈ℤ}z^{j²}; ramanujanTheta(x,y)=∑_{j∈ℤ}x^{j(j+1)/2}y^{j(j-1)/2}. The series over n≥0 with summand qPoch (-(q ^ 2)) (q ^ 2) n * q ^ (n * (n + 1)) / qPoch q q (2 * n + 1) converges absolutely with sum ramanujanTheta q (q ^ 5) / thetaPhi (-(q ^ 2)). The denominator thetaPhi (-(q ^ 2)) is nonzero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.13, p. 88.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi

namespace RamanujanLostNotebook.PartII
theorem entry_4_2_13 (q : ℂ) (hq : ‖q‖ < 1) :
    thetaPhi (-(q ^ 2)) ≠ 0 ∧
    HasSum (fun n : ℕ =>
      qPoch (-(q ^ 2)) (q ^ 2) n * q ^ (n * (n + 1)) / qPoch q q (2 * n + 1))
      (ramanujanTheta q (q ^ 5) / thetaPhi (-(q ^ 2))) := by sorry
end RamanujanLostNotebook.PartII
