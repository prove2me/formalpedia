-- Prove2me | Theorems.hex_de.hex_4f.Thm_syracuse_descent_seven_mod32_mod268435456_wave41_chunk106
-- name    : syracuse_descent_seven_mod32_mod268435456_wave41_chunk106
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:30:02.417279+00:00
-- url     : https://prove2.me/theorems/de4f6312-a732-5ed3-8da7-acd9922b6357
-- title:
--   Syracuse 15-step descent, wave 41 chunk 106 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 41 chunk 106 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d0.hex_26.Def_syracuseSevenMod32New32Step18Wave41Chunk106Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave41_chunk106 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave41Chunk106Classes) :
    syracuseStep^[19] n < n := by sorry
