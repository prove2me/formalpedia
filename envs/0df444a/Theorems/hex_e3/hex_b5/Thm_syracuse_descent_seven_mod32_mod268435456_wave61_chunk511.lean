-- Prove2me | Theorems.hex_e3.hex_b5.Thm_syracuse_descent_seven_mod32_mod268435456_wave61_chunk511
-- name    : syracuse_descent_seven_mod32_mod268435456_wave61_chunk511
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:02:01.257769+00:00
-- url     : https://prove2.me/theorems/e3b5ee5d-3523-594b-b418-74c044c8622d
-- title:
--   Syracuse 15-step descent, wave 61 chunk 511 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 61 chunk 511 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e7.hex_cd.Def_syracuseSevenMod32New32Step18Wave61Chunk511Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave61_chunk511 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave61Chunk511Classes) :
    syracuseStep^[19] n < n := by sorry
