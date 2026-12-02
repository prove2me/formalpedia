-- Prove2me | Theorems.hex_e5.hex_94.Thm_syracuse_descent_seven_mod32_mod268435456_wave47_chunk224
-- name    : syracuse_descent_seven_mod32_mod268435456_wave47_chunk224
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:32:36.958888+00:00
-- url     : https://prove2.me/theorems/e594c261-7f08-5012-9688-414ef865bdfe
-- title:
--   Syracuse 15-step descent, wave 47 chunk 224 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 47 chunk 224 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fb.hex_55.Def_syracuseSevenMod32New32Step18Wave47Chunk224Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave47_chunk224 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave47Chunk224Classes) :
    syracuseStep^[19] n < n := by sorry
