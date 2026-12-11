-- Prove2me | Theorems.hex_df.hex_d6.Thm_Dangalchev2026_path_prism_residual_5
-- name    : Dangalchev2026.path_prism_residual_5
-- status  : Proved
-- author  : @koehnef
-- created : 2026-12-11T16:06:37.014974+00:00
-- url     : https://prove2.me/theorems/dfd623a1-2362-50c8-9ba0-e5494c7b8d00
-- title:
--   Residual closeness of $P_5\bar P_5$
-- statement:
--   The residual closeness of the complementary prism of the path $P_5$ is $109/4$.
-- source:
--   Dangalchev (2026), Closeness of Complementary Prism Graphs, arXiv:2612.06989v1, Theorem 10, evaluated at n=5.

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem path_prism_residual_5 :
    residual (compPrism (pathGraph 5)) = ((109/4 : ℚ) : WithTop ℚ) := by sorry

end Dangalchev2026
