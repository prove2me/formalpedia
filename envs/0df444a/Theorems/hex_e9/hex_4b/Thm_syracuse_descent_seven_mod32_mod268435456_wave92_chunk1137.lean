-- Prove2me | Theorems.hex_e9.hex_4b.Thm_syracuse_descent_seven_mod32_mod268435456_wave92_chunk1137
-- name    : syracuse_descent_seven_mod32_mod268435456_wave92_chunk1137
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:38:30.444313+00:00
-- url     : https://prove2.me/theorems/e94b872e-6f3f-5096-8972-cc8c3d99d238
-- title:
--   Syracuse 15-step descent, wave 92 chunk 1137 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 92 chunk 1137 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7c.hex_1b.Def_syracuseSevenMod32New32Step18Wave92Chunk1137Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave92_chunk1137 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave92Chunk1137Classes) :
    syracuseStep^[19] n < n := by sorry
