-- Prove2me | Theorems.hex_f3.hex_16.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_odd_johnson_diff_ident
-- name    : Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.odd_johnson_diff_ident
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:13:48.799246+00:00
-- url     : https://prove2.me/theorems/f316a66f-2dcf-5019-9cf0-79890d726e90
-- title:
--   Odd johnson diff ident (ARR-2026-7N07CM49FF9TG82R)
-- statement:
--   Formalized theorem `Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.odd_johnson_diff_ident` from **Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons** (`ARR-2026-7N07CM49FF9TG82R`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/RegularSemilatticeDesignsT2LPComplete.lean` (`ARR-2026-7N07CM49FF9TG82R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons", AIRR.SCIENCE record ARR-2026-7N07CM49FF9TG82R, https://airr.science/papers/ARR-2026-7N07CM49FF9TG82R/ — lean/RegularSemilatticeDesignsT2LPComplete.lean#L2694-L2725

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.odd_johnson_diff_ident (p i : Int) :
    (4 * p + 2 - i) * (p + 1 - i) - (2 * p + 1 - i) * (2 * p + 1 - i) =
      (2 * p + 1) - (p + 1) * i := by sorry
