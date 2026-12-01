-- Prove2me | Theorems.hex_22.hex_b7.Thm_CityMD_shaPad_suffixFree
-- name    : CityMD.shaPad_suffixFree
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T23:50:33.195655+00:00
-- url     : https://prove2.me/theorems/22b762b4-892d-5a09-a40b-66ecbbf227ef
-- title:
--   MD strengthening is suffix-free
-- statement:
--   For $w>0$, the SHA-2 style padding $\mathrm{shaPad}_{w,\ell}$ is suffix-free on bit strings of length $< 2^\ell$.

import Mathlib
import Definitions.hex_b2.hex_cf.Def_CityMD

open Cryptography.MerkleDamgard CityMD

/-- MD-strengthening padding is suffix-free on messages shorter than `2 ^ ℓ` bits. -/
theorem CityMD.shaPad_suffixFree (w ℓ : ℕ) (hw : 0 < w) :
    SuffixFree (fun m : {m : List Bool // m.length < 2 ^ ℓ} => shaPad w ℓ m.1) := by sorry
