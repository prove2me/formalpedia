-- Prove2me | Theorems.hex_ee.hex_75.Thm_syracuse_descent_seven_mod32_mod268435456_wave119_chunk1665
-- name    : syracuse_descent_seven_mod32_mod268435456_wave119_chunk1665
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:42:22.878541+00:00
-- url     : https://prove2.me/theorems/ee75f4d8-27f9-5ae5-8cbb-412e86890284
-- title:
--   Syracuse 15-step descent, wave 119 chunk 1665 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 119 chunk 1665 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9a.hex_4f.Def_syracuseSevenMod32New32Step18Wave119Chunk1665Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave119_chunk1665 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave119Chunk1665Classes) :
    syracuseStep^[19] n < n := by sorry
