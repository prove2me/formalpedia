-- Prove2me | Theorems.hex_fc.hex_ab.Thm_syracuse_descent_seven_mod32_mod268435456_wave66_chunk606
-- name    : syracuse_descent_seven_mod32_mod268435456_wave66_chunk606
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:55:26.425843+00:00
-- url     : https://prove2.me/theorems/fcabd6ce-1b48-5bea-a288-a7d92ade4060
-- title:
--   Syracuse 15-step descent, wave 66 chunk 606 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 66 chunk 606 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_24.hex_d9.Def_syracuseSevenMod32New32Step18Wave66Chunk606Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave66_chunk606 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave66Chunk606Classes) :
    syracuseStep^[19] n < n := by sorry
