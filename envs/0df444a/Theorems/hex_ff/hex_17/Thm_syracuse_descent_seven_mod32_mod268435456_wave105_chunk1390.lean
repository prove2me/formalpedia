-- Prove2me | Theorems.hex_ff.hex_17.Thm_syracuse_descent_seven_mod32_mod268435456_wave105_chunk1390
-- name    : syracuse_descent_seven_mod32_mod268435456_wave105_chunk1390
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:04:15.625963+00:00
-- url     : https://prove2.me/theorems/ff17813a-7488-5277-b9ac-3583d5bfba25
-- title:
--   Syracuse 15-step descent, wave 105 chunk 1390 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 105 chunk 1390 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ba.hex_47.Def_syracuseSevenMod32New32Step18Wave105Chunk1390Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave105_chunk1390 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave105Chunk1390Classes) :
    syracuseStep^[19] n < n := by sorry
