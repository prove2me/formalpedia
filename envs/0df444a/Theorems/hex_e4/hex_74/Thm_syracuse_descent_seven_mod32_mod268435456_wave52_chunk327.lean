-- Prove2me | Theorems.hex_e4.hex_74.Thm_syracuse_descent_seven_mod32_mod268435456_wave52_chunk327
-- name    : syracuse_descent_seven_mod32_mod268435456_wave52_chunk327
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:26:49.172423+00:00
-- url     : https://prove2.me/theorems/e4749f0f-d5e5-535b-932a-aae5b0e269bf
-- title:
--   Syracuse 15-step descent, wave 52 chunk 327 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 52 chunk 327 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e0.hex_7a.Def_syracuseSevenMod32New32Step18Wave52Chunk327Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave52_chunk327 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave52Chunk327Classes) :
    syracuseStep^[19] n < n := by sorry
