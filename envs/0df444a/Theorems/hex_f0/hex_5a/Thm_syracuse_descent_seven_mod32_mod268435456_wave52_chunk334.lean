-- Prove2me | Theorems.hex_f0.hex_5a.Thm_syracuse_descent_seven_mod32_mod268435456_wave52_chunk334
-- name    : syracuse_descent_seven_mod32_mod268435456_wave52_chunk334
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:26:49.559146+00:00
-- url     : https://prove2.me/theorems/f05a1224-77a5-556b-9524-5d40870337d0
-- title:
--   Syracuse 15-step descent, wave 52 chunk 334 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 52 chunk 334 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6b.hex_ca.Def_syracuseSevenMod32New32Step18Wave52Chunk334Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave52_chunk334 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave52Chunk334Classes) :
    syracuseStep^[19] n < n := by sorry
