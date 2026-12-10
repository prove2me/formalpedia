-- Prove2me | Theorems.hex_e2.hex_d6.Thm_Dangalchev2026_p3_values
-- name    : Dangalchev2026.p3_values
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:40:08.772251+00:00
-- url     : https://prove2.me/theorems/e2d6902c-f0f5-5aaf-ae90-5ac8767d49f8
-- title:
--   $C$, $R$ and $A$ of $P_3\bar P_3$
-- statement:
--   $C(P_3\bar P_3)=10$, $R(P_3\bar P_3)=15/2$ and $A(P_3\bar P_3)=11$.
-- source:
--   C. Dangalchev, Closeness of Complementary Prism Graphs, arXiv:2612.06989v1 (2026), Theorems 9 to 11 at $n=3$

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem p3_values :
    closeness (compPrism (pathGraph 3)) = 10 ∧
    residual (compPrism (pathGraph 3)) = ((15 / 2 : ℚ) : WithTop ℚ) ∧
    additional (compPrism (pathGraph 3)) = ((11 : ℚ) : WithBot ℚ) := by sorry

end Dangalchev2026
