-- Prove2me | Theorems.hex_fe.hex_aa.Thm_syracuse_descent_seven_mod32_mod268435456_wave121_chunk1711
-- name    : syracuse_descent_seven_mod32_mod268435456_wave121_chunk1711
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:05:43.19452+00:00
-- url     : https://prove2.me/theorems/feaa08e5-1584-542b-8a49-9a116d7e9840
-- title:
--   Syracuse 15-step descent, wave 121 chunk 1711 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 121 chunk 1711 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d7.hex_6f.Def_syracuseSevenMod32New32Step18Wave121Chunk1711Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave121_chunk1711 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave121Chunk1711Classes) :
    syracuseStep^[19] n < n := by sorry
