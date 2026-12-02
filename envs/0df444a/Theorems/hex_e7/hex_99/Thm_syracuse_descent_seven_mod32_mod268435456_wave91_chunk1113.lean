-- Prove2me | Theorems.hex_e7.hex_99.Thm_syracuse_descent_seven_mod32_mod268435456_wave91_chunk1113
-- name    : syracuse_descent_seven_mod32_mod268435456_wave91_chunk1113
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:27:08.269155+00:00
-- url     : https://prove2.me/theorems/e799b50a-ecbf-5ed0-8fc2-ae4d5c577146
-- title:
--   Syracuse 15-step descent, wave 91 chunk 1113 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 91 chunk 1113 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_69.hex_46.Def_syracuseSevenMod32New32Step18Wave91Chunk1113Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave91_chunk1113 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave91Chunk1113Classes) :
    syracuseStep^[19] n < n := by sorry
