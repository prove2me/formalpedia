-- Prove2me | Theorems.hex_f9.hex_b7.Thm_syracuse_descent_seven_mod32_mod268435456_wave49_chunk265
-- name    : syracuse_descent_seven_mod32_mod268435456_wave49_chunk265
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:53:27.654064+00:00
-- url     : https://prove2.me/theorems/f9b74895-1c79-532d-974a-13eff9a30279
-- title:
--   Syracuse 15-step descent, wave 49 chunk 265 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 49 chunk 265 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ab.hex_1b.Def_syracuseSevenMod32New32Step18Wave49Chunk265Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave49_chunk265 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave49Chunk265Classes) :
    syracuseStep^[19] n < n := by sorry
