-- Prove2me | Theorems.hex_fb.hex_c7.Thm_Airr_8DCR4W_DerandSunflowerSharp_fact_le_fact_mul_pow
-- name    : Airr_8DCR4W.DerandSunflowerSharp.fact_le_fact_mul_pow
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:56:51.621131+00:00
-- url     : https://prove2.me/theorems/fbc74886-d920-5578-bfb0-afdf5b7e8e89
-- title:
--   Fact le fact mul pow (ARR-2026-4AFZZAA4FM8DCR4W)
-- statement:
--   Formalized theorem `Airr_8DCR4W.DerandSunflowerSharp.fact_le_fact_mul_pow` from **Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derandomized Sunflowers** (`ARR-2026-4AFZZAA4FM8DCR4W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L348-L364

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.fact_le_fact_mul_pow (m : Nat) :
    ∀ d : Nat, fact (m + d) ≤ fact m * (m + d) ^ d := by sorry
