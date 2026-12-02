-- Prove2me | Theorems.hex_ea.hex_63.Thm_syracuse_descent_seven_mod32_mod268435456_wave30_chunk214
-- name    : syracuse_descent_seven_mod32_mod268435456_wave30_chunk214
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:27:24.00098+00:00
-- url     : https://prove2.me/theorems/ea63a099-d211-53b0-817b-bc1a4f7b3235
-- title:
--   Syracuse 15-step descent, wave 30 chunk 214 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 30 chunk 214 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_17.hex_50.Def_syracuseSevenMod32New30Step14Wave30Chunk214Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave30_chunk214 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave30Chunk214Classes) :
    syracuseStep^[15] n < n := by sorry
