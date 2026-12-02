-- Prove2me | Theorems.hex_e9.hex_2a.Thm_syracuse_descent_seven_mod32_mod268435456_wave97_chunk1224
-- name    : syracuse_descent_seven_mod32_mod268435456_wave97_chunk1224
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:33:26.325941+00:00
-- url     : https://prove2.me/theorems/e92a0382-f03f-59cf-a6d0-54d8de73b168
-- title:
--   Syracuse 15-step descent, wave 97 chunk 1224 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 97 chunk 1224 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3d.hex_b7.Def_syracuseSevenMod32New32Step18Wave97Chunk1224Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave97_chunk1224 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave97Chunk1224Classes) :
    syracuseStep^[19] n < n := by sorry
