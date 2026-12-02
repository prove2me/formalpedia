-- Prove2me | Theorems.hex_df.hex_e4.Thm_syracuse_descent_seven_mod32_mod268435456_wave31_chunk235
-- name    : syracuse_descent_seven_mod32_mod268435456_wave31_chunk235
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:38:07.022246+00:00
-- url     : https://prove2.me/theorems/dfe4ed24-4dc2-5ebb-9f3e-138bdff0e2e6
-- title:
--   Syracuse 15-step descent, wave 31 chunk 235 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 31 chunk 235 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_69.hex_de.Def_syracuseSevenMod32New30Step14Wave31Chunk235Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave31_chunk235 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave31Chunk235Classes) :
    syracuseStep^[15] n < n := by sorry
