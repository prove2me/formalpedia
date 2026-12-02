-- Prove2me | Theorems.hex_f1.hex_56.Thm_syracuse_descent_seven_mod32_mod268435456_wave37_chunk27
-- name    : syracuse_descent_seven_mod32_mod268435456_wave37_chunk27
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:48:07.336937+00:00
-- url     : https://prove2.me/theorems/f1561887-9ac9-58f0-9cc7-f98ae3db0507
-- title:
--   Syracuse 15-step descent, wave 37 chunk 27 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 37 chunk 27 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5b.hex_28.Def_syracuseSevenMod32New32Step18Wave37Chunk27Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave37_chunk27 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave37Chunk27Classes) :
    syracuseStep^[19] n < n := by sorry
