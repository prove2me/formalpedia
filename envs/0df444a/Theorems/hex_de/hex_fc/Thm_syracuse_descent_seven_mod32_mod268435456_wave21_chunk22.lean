-- Prove2me | Theorems.hex_de.hex_fc.Thm_syracuse_descent_seven_mod32_mod268435456_wave21_chunk22
-- name    : syracuse_descent_seven_mod32_mod268435456_wave21_chunk22
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:55:57.151327+00:00
-- url     : https://prove2.me/theorems/defc48a4-2efe-5670-afb8-9df354a3aba3
-- title:
--   Syracuse 15-step descent, wave 21 chunk 22 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 21 chunk 22 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a5.hex_1e.Def_syracuseSevenMod32New30Step14Wave21Chunk22Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave21_chunk22 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave21Chunk22Classes) :
    syracuseStep^[15] n < n := by sorry
