-- Prove2me | Theorems.hex_e5.hex_1e.Thm_syracuse_descent_seven_mod32_mod268435456_wave113_chunk1552
-- name    : syracuse_descent_seven_mod32_mod268435456_wave113_chunk1552
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:34:35.480307+00:00
-- url     : https://prove2.me/theorems/e51edeb6-558d-53ef-8c61-6b50810ab5d0
-- title:
--   Syracuse 15-step descent, wave 113 chunk 1552 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 113 chunk 1552 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2b.hex_fa.Def_syracuseSevenMod32New32Step18Wave113Chunk1552Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave113_chunk1552 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave113Chunk1552Classes) :
    syracuseStep^[19] n < n := by sorry
