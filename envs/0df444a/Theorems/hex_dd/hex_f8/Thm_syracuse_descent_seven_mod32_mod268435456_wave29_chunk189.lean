-- Prove2me | Theorems.hex_dd.hex_f8.Thm_syracuse_descent_seven_mod32_mod268435456_wave29_chunk189
-- name    : syracuse_descent_seven_mod32_mod268435456_wave29_chunk189
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:16:59.828742+00:00
-- url     : https://prove2.me/theorems/ddf8c212-dc2e-5967-8698-63e31cf2d5ff
-- title:
--   Syracuse 15-step descent, wave 29 chunk 189 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 29 chunk 189 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d8.hex_6b.Def_syracuseSevenMod32New30Step14Wave29Chunk189Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave29_chunk189 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave29Chunk189Classes) :
    syracuseStep^[15] n < n := by sorry
