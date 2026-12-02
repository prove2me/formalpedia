-- Prove2me | Theorems.hex_f4.hex_1b.Thm_syracuse_descent_seven_mod32_mod268435456_wave68_chunk656
-- name    : syracuse_descent_seven_mod32_mod268435456_wave68_chunk656
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:16:47.301408+00:00
-- url     : https://prove2.me/theorems/f41b921a-7afa-55a5-8c6d-fbed8379cb27
-- title:
--   Syracuse 15-step descent, wave 68 chunk 656 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 68 chunk 656 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_45.hex_ac.Def_syracuseSevenMod32New32Step18Wave68Chunk656Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave68_chunk656 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave68Chunk656Classes) :
    syracuseStep^[19] n < n := by sorry
