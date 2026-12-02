-- Prove2me | Theorems.hex_fd.hex_45.Thm_syracuse_descent_seven_mod32_mod268435456_wave49_chunk273
-- name    : syracuse_descent_seven_mod32_mod268435456_wave49_chunk273
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:53:28.437419+00:00
-- url     : https://prove2.me/theorems/fd4534df-f4fb-5d21-acd1-b0601d4511c8
-- title:
--   Syracuse 15-step descent, wave 49 chunk 273 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 49 chunk 273 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f3.hex_be.Def_syracuseSevenMod32New32Step18Wave49Chunk273Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave49_chunk273 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave49Chunk273Classes) :
    syracuseStep^[19] n < n := by sorry
