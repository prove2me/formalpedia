-- Prove2me | Theorems.hex_e0.hex_17.Thm_syracuse_descent_seven_mod32_mod268435456_wave59_chunk473
-- name    : syracuse_descent_seven_mod32_mod268435456_wave59_chunk473
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:40:54.59659+00:00
-- url     : https://prove2.me/theorems/e0179b7f-8f22-50d5-87ab-838020dad489
-- title:
--   Syracuse 15-step descent, wave 59 chunk 473 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 59 chunk 473 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_eb.hex_df.Def_syracuseSevenMod32New32Step18Wave59Chunk473Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave59_chunk473 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave59Chunk473Classes) :
    syracuseStep^[19] n < n := by sorry
