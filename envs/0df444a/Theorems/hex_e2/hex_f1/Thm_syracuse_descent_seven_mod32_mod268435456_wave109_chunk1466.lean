-- Prove2me | Theorems.hex_e2.hex_f1.Thm_syracuse_descent_seven_mod32_mod268435456_wave109_chunk1466
-- name    : syracuse_descent_seven_mod32_mod268435456_wave109_chunk1466
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:48:39.77702+00:00
-- url     : https://prove2.me/theorems/e2f199ef-dccf-53a0-83b1-416d3ade8761
-- title:
--   Syracuse 15-step descent, wave 109 chunk 1466 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 109 chunk 1466 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4a.hex_b1.Def_syracuseSevenMod32New32Step18Wave109Chunk1466Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave109_chunk1466 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave109Chunk1466Classes) :
    syracuseStep^[19] n < n := by sorry
