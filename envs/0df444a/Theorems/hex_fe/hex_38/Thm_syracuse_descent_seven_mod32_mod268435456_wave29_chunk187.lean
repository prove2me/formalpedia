-- Prove2me | Theorems.hex_fe.hex_38.Thm_syracuse_descent_seven_mod32_mod268435456_wave29_chunk187
-- name    : syracuse_descent_seven_mod32_mod268435456_wave29_chunk187
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:16:59.227467+00:00
-- url     : https://prove2.me/theorems/fe38b656-c13a-5b32-8ffa-2895fe22d42e
-- title:
--   Syracuse 15-step descent, wave 29 chunk 187 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 29 chunk 187 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_98.hex_1d.Def_syracuseSevenMod32New30Step14Wave29Chunk187Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave29_chunk187 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave29Chunk187Classes) :
    syracuseStep^[15] n < n := by sorry
