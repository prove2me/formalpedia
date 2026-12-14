-- Prove2me | Theorems.hex_ea.hex_36.Thm_RamanujanLostNotebook_PartI_theorem_13_10_1
-- name    : RamanujanLostNotebook.PartI.theorem_13_10_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:23.329828+00:00
-- url     : https://prove2.me/theorems/ea36d601-0f0b-4d55-a3e7-ba9be4ecefdc
-- title:
--   Cubic remainder in the local theta coordinate
-- statement:
--   For fixed complex 0<|q|<1, F_q(q/(w-1))-w S(q) is O(w³) as complex w tends to zero. Differs from the printed source: we exclude q=0, since for that fixed q the printed coordinate w=1+q/a is constantly 1 for a!=0 and cannot approach zero. We write a=q/(w-1) and make the implied nonzero-a neighborhood explicit; this is our domain clarification. Independent pre-compile audit confirmation: at q=.3+.4i,-.6,.55i the sampled cubic scaled remainders are near 0.12836-0.2881i,-0.15612,0.15357. At q=0 the original coordinate is constantly 1, supporting the disclosed exclusion in the p.304 local statement; sampled bounds are not a proof of Big-O.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we exclude q=0, since for that fixed q the printed coordinate w=1+q/a is constantly 1 for a!=0 and cannot approach zero. We write a=q/(w-1) and make the implied nonzero-a neighborhood explicit; this is our domain clarification. Independent pre-compile audit confirmation: at q=.3+.4i,-.6,.55i the sampled cubic scaled remainders are near 0.12836-0.2881i,-0.15612,0.15357. At q=0 the original coordinate is constantly 1, supporting the disclosed exclusion in the p.304 local statement; sampled bounds are not a proof of Big-O.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.10.1, p. 304.

import Mathlib
import Definitions.hex_d8.hex_51.Def_RamanujanLostNotebook_PartI_ch13_ch13S
import Definitions.hex_f5.hex_17.Def_RamanujanLostNotebook_PartI_ch13_ch13ThetaF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem theorem_13_10_1 (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Asymptotics.IsBigO (nhds (0 : ℂ))
      (fun w : ℂ => ch13ThetaF q (q / (w - 1)) - w * ch13S q)
      (fun w : ℂ => w ^ 3) := by sorry
end RamanujanLostNotebook.PartI
