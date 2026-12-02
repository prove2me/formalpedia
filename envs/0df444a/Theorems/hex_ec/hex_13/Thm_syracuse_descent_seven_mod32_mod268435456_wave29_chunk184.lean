-- Prove2me | Theorems.hex_ec.hex_13.Thm_syracuse_descent_seven_mod32_mod268435456_wave29_chunk184
-- name    : syracuse_descent_seven_mod32_mod268435456_wave29_chunk184
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:16:59.007176+00:00
-- url     : https://prove2.me/theorems/ec13a3ba-d18f-52ea-967f-d13f0da9a7ea
-- title:
--   Syracuse 15-step descent, wave 29 chunk 184 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 29 chunk 184 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c0.hex_b3.Def_syracuseSevenMod32New30Step14Wave29Chunk184Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave29_chunk184 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave29Chunk184Classes) :
    syracuseStep^[15] n < n := by sorry
