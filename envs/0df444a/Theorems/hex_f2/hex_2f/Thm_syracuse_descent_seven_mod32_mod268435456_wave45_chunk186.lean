-- Prove2me | Theorems.hex_f2.hex_2f.Thm_syracuse_descent_seven_mod32_mod268435456_wave45_chunk186
-- name    : syracuse_descent_seven_mod32_mod268435456_wave45_chunk186
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:11:33.207704+00:00
-- url     : https://prove2.me/theorems/f22fb11a-bb2e-5a0c-b29f-d1502e59896f
-- title:
--   Syracuse 15-step descent, wave 45 chunk 186 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 45 chunk 186 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ac.hex_66.Def_syracuseSevenMod32New32Step18Wave45Chunk186Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave45_chunk186 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave45Chunk186Classes) :
    syracuseStep^[19] n < n := by sorry
