-- Prove2me | Theorems.hex_e8.hex_90.Thm_syracuse_descent_seven_mod32_mod268435456_wave45_chunk191
-- name    : syracuse_descent_seven_mod32_mod268435456_wave45_chunk191
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:11:33.301167+00:00
-- url     : https://prove2.me/theorems/e890311f-54a4-5cf9-88e5-64944505bf75
-- title:
--   Syracuse 15-step descent, wave 45 chunk 191 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 45 chunk 191 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_13.hex_51.Def_syracuseSevenMod32New32Step18Wave45Chunk191Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave45_chunk191 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave45Chunk191Classes) :
    syracuseStep^[19] n < n := by sorry
