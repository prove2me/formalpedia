-- Prove2me | Theorems.hex_e0.hex_69.Thm_syracuse_descent_seven_mod32_mod268435456_wave28_chunk174
-- name    : syracuse_descent_seven_mod32_mod268435456_wave28_chunk174
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:06:39.732723+00:00
-- url     : https://prove2.me/theorems/e0690c02-0561-5e41-8477-aecadcb5c7c9
-- title:
--   Syracuse 15-step descent, wave 28 chunk 174 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 28 chunk 174 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_21.hex_60.Def_syracuseSevenMod32New30Step14Wave28Chunk174Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave28_chunk174 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave28Chunk174Classes) :
    syracuseStep^[15] n < n := by sorry
