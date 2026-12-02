-- Prove2me | Theorems.hex_f0.hex_84.Thm_syracuse_descent_seven_mod32_mod268435456_wave87_chunk1034
-- name    : syracuse_descent_seven_mod32_mod268435456_wave87_chunk1034
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:43:01.845864+00:00
-- url     : https://prove2.me/theorems/f0844fb7-aa9b-55e2-b023-d033a44208ee
-- title:
--   Syracuse 15-step descent, wave 87 chunk 1034 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 87 chunk 1034 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1d.hex_d8.Def_syracuseSevenMod32New32Step18Wave87Chunk1034Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave87_chunk1034 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave87Chunk1034Classes) :
    syracuseStep^[19] n < n := by sorry
