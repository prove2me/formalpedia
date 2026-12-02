-- Prove2me | Theorems.hex_e1.hex_d8.Thm_syracuse_descent_seven_mod32_mod268435456_wave93_chunk1144
-- name    : syracuse_descent_seven_mod32_mod268435456_wave93_chunk1144
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:49:05.319429+00:00
-- url     : https://prove2.me/theorems/e1d82f17-0a34-5966-b32c-cf1bd4cd12d8
-- title:
--   Syracuse 15-step descent, wave 93 chunk 1144 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 93 chunk 1144 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4f.hex_68.Def_syracuseSevenMod32New32Step18Wave93Chunk1144Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave93_chunk1144 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave93Chunk1144Classes) :
    syracuseStep^[19] n < n := by sorry
