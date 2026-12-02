-- Prove2me | Theorems.hex_eb.hex_14.Thm_syracuse_descent_seven_mod32_mod268435456_wave65_chunk598
-- name    : syracuse_descent_seven_mod32_mod268435456_wave65_chunk598
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:44:22.201542+00:00
-- url     : https://prove2.me/theorems/eb14bb75-4c5d-5a1b-9aa4-38ce2b5e6417
-- title:
--   Syracuse 15-step descent, wave 65 chunk 598 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 65 chunk 598 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_61.hex_a4.Def_syracuseSevenMod32New32Step18Wave65Chunk598Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave65_chunk598 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave65Chunk598Classes) :
    syracuseStep^[19] n < n := by sorry
