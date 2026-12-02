-- Prove2me | Theorems.hex_df.hex_8e.Thm_syracuse_descent_seven_mod32_mod268435456_wave32_chunk242
-- name    : syracuse_descent_seven_mod32_mod268435456_wave32_chunk242
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:48:54.892158+00:00
-- url     : https://prove2.me/theorems/df8e8fc3-cbe7-5498-a8be-a9dafb00eb1a
-- title:
--   Syracuse 15-step descent, wave 32 chunk 242 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 32 chunk 242 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3a.hex_2f.Def_syracuseSevenMod32New30Step14Wave32Chunk242Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave32_chunk242 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave32Chunk242Classes) :
    syracuseStep^[15] n < n := by sorry
