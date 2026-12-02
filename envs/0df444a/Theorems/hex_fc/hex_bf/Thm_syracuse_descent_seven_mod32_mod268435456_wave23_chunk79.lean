-- Prove2me | Theorems.hex_fc.hex_bf.Thm_syracuse_descent_seven_mod32_mod268435456_wave23_chunk79
-- name    : syracuse_descent_seven_mod32_mod268435456_wave23_chunk79
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:16:46.841087+00:00
-- url     : https://prove2.me/theorems/fcbf6502-e9fc-5f13-8fae-d5f2b12493a3
-- title:
--   Syracuse 15-step descent, wave 23 chunk 79 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 23 chunk 79 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d5.hex_50.Def_syracuseSevenMod32New30Step14Wave23Chunk79Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave23_chunk79 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave23Chunk79Classes) :
    syracuseStep^[15] n < n := by sorry
