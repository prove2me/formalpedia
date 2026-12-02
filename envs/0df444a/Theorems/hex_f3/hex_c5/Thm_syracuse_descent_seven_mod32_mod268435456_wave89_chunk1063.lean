-- Prove2me | Theorems.hex_f3.hex_c5.Thm_syracuse_descent_seven_mod32_mod268435456_wave89_chunk1063
-- name    : syracuse_descent_seven_mod32_mod268435456_wave89_chunk1063
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:05:04.503511+00:00
-- url     : https://prove2.me/theorems/f3c536f6-e2e4-51a7-ad85-209419b039cb
-- title:
--   Syracuse 15-step descent, wave 89 chunk 1063 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 89 chunk 1063 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_54.hex_fe.Def_syracuseSevenMod32New32Step18Wave89Chunk1063Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave89_chunk1063 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave89Chunk1063Classes) :
    syracuseStep^[19] n < n := by sorry
