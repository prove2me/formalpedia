-- Prove2me | Theorems.hex_f5.hex_c6.Thm_syracuse_descent_seven_mod32_mod268435456_wave21_chunk37
-- name    : syracuse_descent_seven_mod32_mod268435456_wave21_chunk37
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:55:59.229163+00:00
-- url     : https://prove2.me/theorems/f5c67a5f-1a83-5022-aa7f-6edc7e7ad47c
-- title:
--   Syracuse 15-step descent, wave 21 chunk 37 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 21 chunk 37 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6e.hex_83.Def_syracuseSevenMod32New30Step14Wave21Chunk37Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave21_chunk37 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave21Chunk37Classes) :
    syracuseStep^[15] n < n := by sorry
