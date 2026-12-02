-- Prove2me | Theorems.hex_e0.hex_b4.Thm_syracuse_descent_seven_mod32_mod268435456_wave69_chunk664
-- name    : syracuse_descent_seven_mod32_mod268435456_wave69_chunk664
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:27:22.67016+00:00
-- url     : https://prove2.me/theorems/e0b420af-507f-54e2-a6ff-6a23983af28f
-- title:
--   Syracuse 15-step descent, wave 69 chunk 664 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 69 chunk 664 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c5.hex_f3.Def_syracuseSevenMod32New32Step18Wave69Chunk664Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave69_chunk664 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave69Chunk664Classes) :
    syracuseStep^[19] n < n := by sorry
