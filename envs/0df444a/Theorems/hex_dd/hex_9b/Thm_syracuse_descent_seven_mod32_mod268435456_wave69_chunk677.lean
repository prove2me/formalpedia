-- Prove2me | Theorems.hex_dd.hex_9b.Thm_syracuse_descent_seven_mod32_mod268435456_wave69_chunk677
-- name    : syracuse_descent_seven_mod32_mod268435456_wave69_chunk677
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:27:22.396867+00:00
-- url     : https://prove2.me/theorems/dd9be514-cddb-51f4-bf5f-81768b2d2aa6
-- title:
--   Syracuse 15-step descent, wave 69 chunk 677 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 69 chunk 677 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8f.hex_a7.Def_syracuseSevenMod32New32Step18Wave69Chunk677Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave69_chunk677 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave69Chunk677Classes) :
    syracuseStep^[19] n < n := by sorry
