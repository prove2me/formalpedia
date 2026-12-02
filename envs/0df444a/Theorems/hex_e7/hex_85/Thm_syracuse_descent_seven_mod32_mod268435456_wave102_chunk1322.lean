-- Prove2me | Theorems.hex_e7.hex_85.Thm_syracuse_descent_seven_mod32_mod268435456_wave102_chunk1322
-- name    : syracuse_descent_seven_mod32_mod268435456_wave102_chunk1322
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:29:14.80837+00:00
-- url     : https://prove2.me/theorems/e785bfde-f69a-5570-ac15-13310ab05adf
-- title:
--   Syracuse 15-step descent, wave 102 chunk 1322 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 102 chunk 1322 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a6.hex_e9.Def_syracuseSevenMod32New32Step18Wave102Chunk1322Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave102_chunk1322 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave102Chunk1322Classes) :
    syracuseStep^[19] n < n := by sorry
