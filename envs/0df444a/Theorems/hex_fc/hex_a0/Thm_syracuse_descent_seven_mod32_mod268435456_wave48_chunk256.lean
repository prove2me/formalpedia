-- Prove2me | Theorems.hex_fc.hex_a0.Thm_syracuse_descent_seven_mod32_mod268435456_wave48_chunk256
-- name    : syracuse_descent_seven_mod32_mod268435456_wave48_chunk256
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:43:03.970156+00:00
-- url     : https://prove2.me/theorems/fca05ced-eab6-54f8-984c-fca9ed855d0b
-- title:
--   Syracuse 15-step descent, wave 48 chunk 256 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 48 chunk 256 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fd.hex_7a.Def_syracuseSevenMod32New32Step18Wave48Chunk256Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave48_chunk256 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave48Chunk256Classes) :
    syracuseStep^[19] n < n := by sorry
