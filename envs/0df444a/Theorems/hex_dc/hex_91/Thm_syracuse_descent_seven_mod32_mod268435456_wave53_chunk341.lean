-- Prove2me | Theorems.hex_dc.hex_91.Thm_syracuse_descent_seven_mod32_mod268435456_wave53_chunk341
-- name    : syracuse_descent_seven_mod32_mod268435456_wave53_chunk341
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:37:16.4104+00:00
-- url     : https://prove2.me/theorems/dc9140e7-cbff-5188-b075-334c2b13f03a
-- title:
--   Syracuse 15-step descent, wave 53 chunk 341 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 53 chunk 341 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_30.hex_3e.Def_syracuseSevenMod32New32Step18Wave53Chunk341Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave53_chunk341 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave53Chunk341Classes) :
    syracuseStep^[19] n < n := by sorry
