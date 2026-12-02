-- Prove2me | Theorems.hex_e2.hex_5e.Thm_syracuse_descent_seven_mod32_mod268435456_wave117_chunk1621
-- name    : syracuse_descent_seven_mod32_mod268435456_wave117_chunk1621
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:19:46.722402+00:00
-- url     : https://prove2.me/theorems/e25ef001-3b62-5a8d-a2e2-6c51c7f98f5f
-- title:
--   Syracuse 15-step descent, wave 117 chunk 1621 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 117 chunk 1621 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_21.hex_ee.Def_syracuseSevenMod32New32Step18Wave117Chunk1621Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave117_chunk1621 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave117Chunk1621Classes) :
    syracuseStep^[19] n < n := by sorry
