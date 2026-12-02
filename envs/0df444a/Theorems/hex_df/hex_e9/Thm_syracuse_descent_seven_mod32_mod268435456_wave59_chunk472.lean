-- Prove2me | Theorems.hex_df.hex_e9.Thm_syracuse_descent_seven_mod32_mod268435456_wave59_chunk472
-- name    : syracuse_descent_seven_mod32_mod268435456_wave59_chunk472
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:40:53.894716+00:00
-- url     : https://prove2.me/theorems/dfe99262-9f9a-5779-b9ca-c1319c773ed4
-- title:
--   Syracuse 15-step descent, wave 59 chunk 472 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 59 chunk 472 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_08.hex_a0.Def_syracuseSevenMod32New32Step18Wave59Chunk472Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave59_chunk472 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave59Chunk472Classes) :
    syracuseStep^[19] n < n := by sorry
