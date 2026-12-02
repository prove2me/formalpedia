-- Prove2me | Theorems.hex_ec.hex_6f.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk308
-- name    : syracuse_descent_seven_mod32_mod268435456_wave35_chunk308
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:22:26.394375+00:00
-- url     : https://prove2.me/theorems/ec6f71f5-1c89-5102-858c-3db64a69a22b
-- title:
--   Syracuse 15-step descent, wave 35 chunk 308 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 35 chunk 308 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b4.hex_c5.Def_syracuseSevenMod32New30Step14Wave35Chunk308Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave35_chunk308 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk308Classes) :
    syracuseStep^[15] n < n := by sorry
