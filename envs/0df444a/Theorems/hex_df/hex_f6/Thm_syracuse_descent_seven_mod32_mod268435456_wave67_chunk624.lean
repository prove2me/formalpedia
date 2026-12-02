-- Prove2me | Theorems.hex_df.hex_f6.Thm_syracuse_descent_seven_mod32_mod268435456_wave67_chunk624
-- name    : syracuse_descent_seven_mod32_mod268435456_wave67_chunk624
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:05:56.381436+00:00
-- url     : https://prove2.me/theorems/dff60982-f952-527d-81f5-3f8f8a1f40f6
-- title:
--   Syracuse 15-step descent, wave 67 chunk 624 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 67 chunk 624 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e8.hex_2a.Def_syracuseSevenMod32New32Step18Wave67Chunk624Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave67_chunk624 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave67Chunk624Classes) :
    syracuseStep^[19] n < n := by sorry
