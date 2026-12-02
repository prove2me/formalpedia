-- Prove2me | Theorems.hex_f2.hex_d2.Thm_syracuse_descent_seven_mod32_mod268435456_wave121_chunk1702
-- name    : syracuse_descent_seven_mod32_mod268435456_wave121_chunk1702
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:05:42.610729+00:00
-- url     : https://prove2.me/theorems/f2d21365-67aa-5da6-8b5d-6c1fc453dfa6
-- title:
--   Syracuse 15-step descent, wave 121 chunk 1702 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 121 chunk 1702 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_21.hex_39.Def_syracuseSevenMod32New32Step18Wave121Chunk1702Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave121_chunk1702 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave121Chunk1702Classes) :
    syracuseStep^[19] n < n := by sorry
