-- Prove2me | Theorems.hex_e9.hex_55.Thm_syracuse_descent_seven_mod32_mod268435456_wave53_chunk347
-- name    : syracuse_descent_seven_mod32_mod268435456_wave53_chunk347
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:37:17.615137+00:00
-- url     : https://prove2.me/theorems/e9552128-2b77-5ba6-b847-16c6ac6b7cf2
-- title:
--   Syracuse 15-step descent, wave 53 chunk 347 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 53 chunk 347 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7b.hex_05.Def_syracuseSevenMod32New32Step18Wave53Chunk347Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave53_chunk347 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave53Chunk347Classes) :
    syracuseStep^[19] n < n := by sorry
