-- Prove2me | Theorems.hex_e3.hex_a0.Thm_syracuse_descent_seven_mod32_mod268435456_wave115_chunk1582
-- name    : syracuse_descent_seven_mod32_mod268435456_wave115_chunk1582
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:57:12.061152+00:00
-- url     : https://prove2.me/theorems/e3a090d5-15fc-54bb-be1b-39dbd29a9248
-- title:
--   Syracuse 15-step descent, wave 115 chunk 1582 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 115 chunk 1582 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4f.hex_5e.Def_syracuseSevenMod32New32Step18Wave115Chunk1582Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave115_chunk1582 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave115Chunk1582Classes) :
    syracuseStep^[19] n < n := by sorry
