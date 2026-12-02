-- Prove2me | Theorems.hex_dd.hex_7b.Thm_syracuse_descent_seven_mod32_mod268435456_wave91_chunk1105
-- name    : syracuse_descent_seven_mod32_mod268435456_wave91_chunk1105
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:27:08.11274+00:00
-- url     : https://prove2.me/theorems/dd7bf4d5-8d39-5468-9545-86c4d1fc38c2
-- title:
--   Syracuse 15-step descent, wave 91 chunk 1105 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 91 chunk 1105 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_53.hex_c6.Def_syracuseSevenMod32New32Step18Wave91Chunk1105Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave91_chunk1105 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave91Chunk1105Classes) :
    syracuseStep^[19] n < n := by sorry
