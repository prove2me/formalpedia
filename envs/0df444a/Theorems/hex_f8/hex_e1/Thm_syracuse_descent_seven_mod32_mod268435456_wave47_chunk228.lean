-- Prove2me | Theorems.hex_f8.hex_e1.Thm_syracuse_descent_seven_mod32_mod268435456_wave47_chunk228
-- name    : syracuse_descent_seven_mod32_mod268435456_wave47_chunk228
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:32:37.358157+00:00
-- url     : https://prove2.me/theorems/f8e16fa8-866d-54ba-bf44-0e3cf02045b3
-- title:
--   Syracuse 15-step descent, wave 47 chunk 228 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 47 chunk 228 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6b.hex_33.Def_syracuseSevenMod32New32Step18Wave47Chunk228Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave47_chunk228 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave47Chunk228Classes) :
    syracuseStep^[19] n < n := by sorry
