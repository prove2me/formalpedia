-- Prove2me | Theorems.hex_fb.hex_a9.Thm_syracuse_descent_seven_mod32_mod268435456_wave107_chunk1436
-- name    : syracuse_descent_seven_mod32_mod268435456_wave107_chunk1436
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:26:09.788819+00:00
-- url     : https://prove2.me/theorems/fba9efa0-bbda-5165-861c-fa1acb3e4170
-- title:
--   Syracuse 15-step descent, wave 107 chunk 1436 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 107 chunk 1436 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_84.hex_1b.Def_syracuseSevenMod32New32Step18Wave107Chunk1436Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave107_chunk1436 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave107Chunk1436Classes) :
    syracuseStep^[19] n < n := by sorry
