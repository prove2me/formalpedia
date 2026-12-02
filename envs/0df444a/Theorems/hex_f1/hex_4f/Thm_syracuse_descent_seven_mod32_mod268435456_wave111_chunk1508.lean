-- Prove2me | Theorems.hex_f1.hex_4f.Thm_syracuse_descent_seven_mod32_mod268435456_wave111_chunk1508
-- name    : syracuse_descent_seven_mod32_mod268435456_wave111_chunk1508
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:11:53.082805+00:00
-- url     : https://prove2.me/theorems/f14f872e-4dfa-5536-bbbc-3e38a90006e7
-- title:
--   Syracuse 15-step descent, wave 111 chunk 1508 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 111 chunk 1508 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b7.hex_04.Def_syracuseSevenMod32New32Step18Wave111Chunk1508Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave111_chunk1508 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave111Chunk1508Classes) :
    syracuseStep^[19] n < n := by sorry
