-- Prove2me | Theorems.hex_e7.hex_98.Thm_Airr_8DCR4W_DerandSunflowerSharp_hadamard_krawtchouk_tightness
-- name    : Airr_8DCR4W.DerandSunflowerSharp.hadamard_krawtchouk_tightness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:00:07.848111+00:00
-- url     : https://prove2.me/theorems/e7980f5c-a7ec-58ed-929d-66e0fad31bfd
-- title:
--   Hadamard krawtchouk tightness: Exact Hadamard even-2 Krawtchouk tightness (`r = 2^m - 1`, `k = 1`, `q = 1/2`)
-- statement:
--   Exact Hadamard even-2 Krawtchouk tightness (`r = 2^m - 1`, `k = 1`, `q = 1/2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8DCR4W.DerandSunflowerSharp.hadamard_krawtchouk_tightness` from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L1248-L1255

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.hadamard_krawtchouk_tightness (m : Nat) :
    sumBinom (2 ^ m - 1) 1 = 2 ^ m := by sorry
