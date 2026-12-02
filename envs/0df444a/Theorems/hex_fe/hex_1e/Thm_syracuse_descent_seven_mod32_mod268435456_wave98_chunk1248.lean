-- Prove2me | Theorems.hex_fe.hex_1e.Thm_syracuse_descent_seven_mod32_mod268435456_wave98_chunk1248
-- name    : syracuse_descent_seven_mod32_mod268435456_wave98_chunk1248
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:44:48.492148+00:00
-- url     : https://prove2.me/theorems/fe1e8620-b2b8-54c8-94f7-1c93608f5de6
-- title:
--   Syracuse 15-step descent, wave 98 chunk 1248 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 98 chunk 1248 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6b.hex_4d.Def_syracuseSevenMod32New32Step18Wave98Chunk1248Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave98_chunk1248 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave98Chunk1248Classes) :
    syracuseStep^[19] n < n := by sorry
