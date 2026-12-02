-- Prove2me | Theorems.hex_ff.hex_85.Thm_syracuse_descent_seven_mod32_mod268435456_wave115_chunk1594
-- name    : syracuse_descent_seven_mod32_mod268435456_wave115_chunk1594
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:57:13.017371+00:00
-- url     : https://prove2.me/theorems/ff850736-afb0-5023-b8cc-4fd0275f72b7
-- title:
--   Syracuse 15-step descent, wave 115 chunk 1594 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 115 chunk 1594 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e6.hex_d7.Def_syracuseSevenMod32New32Step18Wave115Chunk1594Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave115_chunk1594 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave115Chunk1594Classes) :
    syracuseStep^[19] n < n := by sorry
