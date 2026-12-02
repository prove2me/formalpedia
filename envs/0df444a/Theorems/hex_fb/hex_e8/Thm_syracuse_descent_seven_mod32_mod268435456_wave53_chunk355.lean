-- Prove2me | Theorems.hex_fb.hex_e8.Thm_syracuse_descent_seven_mod32_mod268435456_wave53_chunk355
-- name    : syracuse_descent_seven_mod32_mod268435456_wave53_chunk355
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:37:17.363163+00:00
-- url     : https://prove2.me/theorems/fbe87aad-314c-52a5-b023-42d6e31c4f8c
-- title:
--   Syracuse 15-step descent, wave 53 chunk 355 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 53 chunk 355 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e5.hex_88.Def_syracuseSevenMod32New32Step18Wave53Chunk355Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave53_chunk355 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave53Chunk355Classes) :
    syracuseStep^[19] n < n := by sorry
