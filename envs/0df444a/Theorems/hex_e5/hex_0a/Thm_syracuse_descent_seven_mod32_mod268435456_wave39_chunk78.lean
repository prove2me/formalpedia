-- Prove2me | Theorems.hex_e5.hex_0a.Thm_syracuse_descent_seven_mod32_mod268435456_wave39_chunk78
-- name    : syracuse_descent_seven_mod32_mod268435456_wave39_chunk78
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:08:51.563802+00:00
-- url     : https://prove2.me/theorems/e50a6868-4465-58a6-865c-1a1b558a5ee6
-- title:
--   Syracuse 15-step descent, wave 39 chunk 78 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 39 chunk 78 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_12.hex_e8.Def_syracuseSevenMod32New32Step18Wave39Chunk78Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave39_chunk78 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave39Chunk78Classes) :
    syracuseStep^[19] n < n := by sorry
