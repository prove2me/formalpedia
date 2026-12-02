-- Prove2me | Theorems.hex_f4.hex_58.Thm_syracuse_descent_seven_mod32_mod268435456_wave68_chunk658
-- name    : syracuse_descent_seven_mod32_mod268435456_wave68_chunk658
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:16:48.431424+00:00
-- url     : https://prove2.me/theorems/f458f48a-0035-56af-8774-f022d3b0de3d
-- title:
--   Syracuse 15-step descent, wave 68 chunk 658 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 68 chunk 658 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f5.hex_7d.Def_syracuseSevenMod32New32Step18Wave68Chunk658Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave68_chunk658 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave68Chunk658Classes) :
    syracuseStep^[19] n < n := by sorry
