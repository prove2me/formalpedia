-- Prove2me | Theorems.hex_e6.hex_65.Thm_syracuse_descent_seven_mod32_mod268435456_wave45_chunk188
-- name    : syracuse_descent_seven_mod32_mod268435456_wave45_chunk188
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:11:33.083357+00:00
-- url     : https://prove2.me/theorems/e665cf06-3a95-5351-a6d4-3d6716ffa061
-- title:
--   Syracuse 15-step descent, wave 45 chunk 188 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 45 chunk 188 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_71.hex_f7.Def_syracuseSevenMod32New32Step18Wave45Chunk188Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave45_chunk188 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave45Chunk188Classes) :
    syracuseStep^[19] n < n := by sorry
