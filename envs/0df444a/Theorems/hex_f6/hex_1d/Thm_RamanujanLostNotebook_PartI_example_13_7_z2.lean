-- Prove2me | Theorems.hex_f6.hex_1d.Thm_RamanujanLostNotebook_PartI_example_13_7_z2
-- name    : RamanujanLostNotebook.PartI.example_13_7_z2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:30.189009+00:00
-- url     : https://prove2.me/theorems/f61dac58-4b42-4a3f-aa35-9df44599e95c
-- title:
--   Normalized small-zero expansion 2
-- statement:
--   For the N=2 indexed K-infinity zero, the normalized quantity -q^(2N) z_N differs from the polynomial with coefficient list [1, 0, -1, 1, -2, 4, -7, 11, -18, 33] by O(q^10) as real q decreases to zero (the list starts at degree zero). Differs from the printed source: the unnumbered Section 13.7 example is represented as a fixed-order asymptotic remainder rather than an unspecified ellipsis; this is our precise interpretation. Independent pre-compile audit confirmation: at q=.02,.01,.005 the next-order scaled remainders are -62.432,-63.689,-64.337, supporting all 10 displayed coefficients of the p.297 example and its disclosed asymptotic reading. Sampled boundedness is not a proof of Big-O.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the unnumbered Section 13.7 example is represented as a fixed-order asymptotic remainder rather than an unspecified ellipsis; this is our precise interpretation. Independent pre-compile audit confirmation: at q=.02,.01,.005 the next-order scaled remainders are -62.432,-63.689,-64.337, supporting all 10 displayed coefficients of the p.297 example and its disclosed asymptotic reading. Sampled boundedness is not a proof of Big-O.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.7, p. 297, unnumbered small-zero display 2.

import Mathlib
import Definitions.hex_96.hex_52.Def_RamanujanLostNotebook_PartI_ch13_ch13KInf
import Definitions.hex_4e.hex_37.Def_RamanujanLostNotebook_PartI_ch13_ch13KInfRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem example_13_7_z2 :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun q : ℝ => -q ^ 4 * ch13KInfRoot q 2 - ((1 : ℝ) * q ^ 0 + (-1 : ℝ) * q ^ 2 + (1 : ℝ) * q ^ 3 + (-2 : ℝ) * q ^ 4 + (4 : ℝ) * q ^ 5 + (-7 : ℝ) * q ^ 6 + (11 : ℝ) * q ^ 7 + (-18 : ℝ) * q ^ 8 + (33 : ℝ) * q ^ 9))
      (fun q : ℝ => q ^ 10) := by sorry
end RamanujanLostNotebook.PartI
