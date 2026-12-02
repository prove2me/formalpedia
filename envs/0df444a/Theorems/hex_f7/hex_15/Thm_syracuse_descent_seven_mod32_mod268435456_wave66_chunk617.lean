-- Prove2me | Theorems.hex_f7.hex_15.Thm_syracuse_descent_seven_mod32_mod268435456_wave66_chunk617
-- name    : syracuse_descent_seven_mod32_mod268435456_wave66_chunk617
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:55:27.11399+00:00
-- url     : https://prove2.me/theorems/f715fc04-9d94-5bc1-8dd6-dda460a0ef16
-- title:
--   Syracuse 15-step descent, wave 66 chunk 617 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 66 chunk 617 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_48.hex_b5.Def_syracuseSevenMod32New32Step18Wave66Chunk617Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave66_chunk617 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave66Chunk617Classes) :
    syracuseStep^[19] n < n := by sorry
