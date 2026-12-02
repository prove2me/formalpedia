-- Prove2me | Theorems.hex_fe.hex_d0.Thm_syracuse_descent_seven_mod32_mod268435456_wave37_chunk33
-- name    : syracuse_descent_seven_mod32_mod268435456_wave37_chunk33
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:48:08.546148+00:00
-- url     : https://prove2.me/theorems/fed0b516-ebde-5f40-8e66-6fd72944aa9e
-- title:
--   Syracuse 15-step descent, wave 37 chunk 33 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 37 chunk 33 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_af.hex_c4.Def_syracuseSevenMod32New32Step18Wave37Chunk33Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave37_chunk33 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave37Chunk33Classes) :
    syracuseStep^[19] n < n := by sorry
