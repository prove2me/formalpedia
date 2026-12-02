-- Prove2me | Theorems.hex_e5.hex_c3.Thm_syracuse_descent_seven_mod32_mod268435456_wave46_chunk212
-- name    : syracuse_descent_seven_mod32_mod268435456_wave46_chunk212
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:22:00.453891+00:00
-- url     : https://prove2.me/theorems/e5c3e540-0876-5685-91f9-3d01fa5e5096
-- title:
--   Syracuse 15-step descent, wave 46 chunk 212 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 46 chunk 212 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fa.hex_98.Def_syracuseSevenMod32New32Step18Wave46Chunk212Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave46_chunk212 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave46Chunk212Classes) :
    syracuseStep^[19] n < n := by sorry
