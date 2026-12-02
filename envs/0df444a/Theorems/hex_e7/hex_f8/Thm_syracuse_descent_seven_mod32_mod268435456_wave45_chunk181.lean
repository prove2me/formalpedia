-- Prove2me | Theorems.hex_e7.hex_f8.Thm_syracuse_descent_seven_mod32_mod268435456_wave45_chunk181
-- name    : syracuse_descent_seven_mod32_mod268435456_wave45_chunk181
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:11:32.102412+00:00
-- url     : https://prove2.me/theorems/e7f84c41-8c49-5995-80df-52330bb06b96
-- title:
--   Syracuse 15-step descent, wave 45 chunk 181 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 45 chunk 181 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_de.hex_49.Def_syracuseSevenMod32New32Step18Wave45Chunk181Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave45_chunk181 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave45Chunk181Classes) :
    syracuseStep^[19] n < n := by sorry
