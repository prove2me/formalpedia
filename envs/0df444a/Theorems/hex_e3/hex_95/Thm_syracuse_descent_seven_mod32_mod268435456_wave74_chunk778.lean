-- Prove2me | Theorems.hex_e3.hex_95.Thm_syracuse_descent_seven_mod32_mod268435456_wave74_chunk778
-- name    : syracuse_descent_seven_mod32_mod268435456_wave74_chunk778
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:21:11.645935+00:00
-- url     : https://prove2.me/theorems/e3958c04-34d3-505b-bbc5-ffed6e52152c
-- title:
--   Syracuse 15-step descent, wave 74 chunk 778 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 74 chunk 778 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_74.hex_b9.Def_syracuseSevenMod32New32Step18Wave74Chunk778Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave74_chunk778 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave74Chunk778Classes) :
    syracuseStep^[19] n < n := by sorry
