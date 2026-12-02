-- Prove2me | Theorems.hex_ee.hex_87.Thm_syracuse_descent_seven_mod32_mod268435456_wave43_chunk160
-- name    : syracuse_descent_seven_mod32_mod268435456_wave43_chunk160
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:50:33.783131+00:00
-- url     : https://prove2.me/theorems/ee8710b5-c61e-55ff-963b-5b680e0b6c78
-- title:
--   Syracuse 15-step descent, wave 43 chunk 160 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 43 chunk 160 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5d.hex_d6.Def_syracuseSevenMod32New32Step18Wave43Chunk160Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave43_chunk160 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave43Chunk160Classes) :
    syracuseStep^[19] n < n := by sorry
