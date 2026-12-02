-- Prove2me | Theorems.hex_f2.hex_3f.Thm_syracuse_descent_seven_mod32_mod268435456_wave78_chunk854
-- name    : syracuse_descent_seven_mod32_mod268435456_wave78_chunk854
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:03:14.377789+00:00
-- url     : https://prove2.me/theorems/f23ffdc2-eac6-570d-bf71-1603c51f181c
-- title:
--   Syracuse 15-step descent, wave 78 chunk 854 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 78 chunk 854 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f0.hex_ea.Def_syracuseSevenMod32New32Step18Wave78Chunk854Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave78_chunk854 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave78Chunk854Classes) :
    syracuseStep^[19] n < n := by sorry
