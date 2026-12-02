-- Prove2me | Theorems.hex_f0.hex_1b.Thm_syracuse_descent_seven_mod32_mod268435456_wave108_chunk1458
-- name    : syracuse_descent_seven_mod32_mod268435456_wave108_chunk1458
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:37:28.513153+00:00
-- url     : https://prove2.me/theorems/f01bfc20-06f8-5c37-8f65-df740f96555d
-- title:
--   Syracuse 15-step descent, wave 108 chunk 1458 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 108 chunk 1458 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1b.hex_e0.Def_syracuseSevenMod32New32Step18Wave108Chunk1458Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave108_chunk1458 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave108Chunk1458Classes) :
    syracuseStep^[19] n < n := by sorry
