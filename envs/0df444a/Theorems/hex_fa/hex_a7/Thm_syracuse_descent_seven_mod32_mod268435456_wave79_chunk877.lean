-- Prove2me | Theorems.hex_fa.hex_a7.Thm_syracuse_descent_seven_mod32_mod268435456_wave79_chunk877
-- name    : syracuse_descent_seven_mod32_mod268435456_wave79_chunk877
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:14:24.346151+00:00
-- url     : https://prove2.me/theorems/faa7bcf8-7da0-5873-b059-1bef9a884a0e
-- title:
--   Syracuse 15-step descent, wave 79 chunk 877 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 79 chunk 877 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ec.hex_ce.Def_syracuseSevenMod32New32Step18Wave79Chunk877Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave79_chunk877 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave79Chunk877Classes) :
    syracuseStep^[19] n < n := by sorry
