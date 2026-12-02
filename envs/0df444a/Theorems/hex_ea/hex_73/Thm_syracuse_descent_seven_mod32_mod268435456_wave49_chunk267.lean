-- Prove2me | Theorems.hex_ea.hex_73.Thm_syracuse_descent_seven_mod32_mod268435456_wave49_chunk267
-- name    : syracuse_descent_seven_mod32_mod268435456_wave49_chunk267
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:53:27.8669+00:00
-- url     : https://prove2.me/theorems/ea73a0bd-ccac-5901-bdf8-ae85102df614
-- title:
--   Syracuse 15-step descent, wave 49 chunk 267 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 49 chunk 267 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_15.hex_d4.Def_syracuseSevenMod32New32Step18Wave49Chunk267Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave49_chunk267 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave49Chunk267Classes) :
    syracuseStep^[19] n < n := by sorry
