-- Prove2me | Theorems.hex_df.hex_78.Thm_syracuse_descent_seven_mod32_mod268435456_wave33_chunk273
-- name    : syracuse_descent_seven_mod32_mod268435456_wave33_chunk273
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:59:52.343175+00:00
-- url     : https://prove2.me/theorems/df78e564-535a-5698-afaa-74afe8c5093f
-- title:
--   Syracuse 15-step descent, wave 33 chunk 273 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 33 chunk 273 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1c.hex_61.Def_syracuseSevenMod32New30Step14Wave33Chunk273Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave33_chunk273 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave33Chunk273Classes) :
    syracuseStep^[15] n < n := by sorry
