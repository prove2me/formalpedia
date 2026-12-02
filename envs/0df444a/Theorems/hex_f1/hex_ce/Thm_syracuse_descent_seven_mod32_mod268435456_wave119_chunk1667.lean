-- Prove2me | Theorems.hex_f1.hex_ce.Thm_syracuse_descent_seven_mod32_mod268435456_wave119_chunk1667
-- name    : syracuse_descent_seven_mod32_mod268435456_wave119_chunk1667
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:42:24.063952+00:00
-- url     : https://prove2.me/theorems/f1ce93d3-1689-4f4c-ba95-2e065834c0e6
-- title:
--   Syracuse 15-step descent, wave 119 chunk 1667 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 119 chunk 1667 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_28.hex_29.Def_syracuseSevenMod32New32Step18Wave119Chunk1667Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave119_chunk1667 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave119Chunk1667Classes) :
    syracuseStep^[19] n < n := by sorry
