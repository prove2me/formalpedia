-- Prove2me | Theorems.hex_f8.hex_20.Thm_syracuse_descent_seven_mod32_mod268435456_wave80_chunk889
-- name    : syracuse_descent_seven_mod32_mod268435456_wave80_chunk889
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:25:00.780588+00:00
-- url     : https://prove2.me/theorems/f820b77c-aa94-53f8-9ebe-eab8bb8b492a
-- title:
--   Syracuse 15-step descent, wave 80 chunk 889 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 80 chunk 889 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_dc.hex_bc.Def_syracuseSevenMod32New32Step18Wave80Chunk889Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave80_chunk889 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave80Chunk889Classes) :
    syracuseStep^[19] n < n := by sorry
