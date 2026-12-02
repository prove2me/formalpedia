-- Prove2me | Theorems.hex_e0.hex_73.Thm_syracuse_descent_seven_mod32_mod268435456_wave21_chunk23
-- name    : syracuse_descent_seven_mod32_mod268435456_wave21_chunk23
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:55:56.405651+00:00
-- url     : https://prove2.me/theorems/e07360c0-8ef6-5ee3-a2a1-290951660d6c
-- title:
--   Syracuse 15-step descent, wave 21 chunk 23 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 21 chunk 23 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_16.hex_93.Def_syracuseSevenMod32New30Step14Wave21Chunk23Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave21_chunk23 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave21Chunk23Classes) :
    syracuseStep^[15] n < n := by sorry
