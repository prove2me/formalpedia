-- Prove2me | Theorems.hex_fa.hex_76.Thm_syracuse_descent_seven_mod32_mod268435456_wave72_chunk722
-- name    : syracuse_descent_seven_mod32_mod268435456_wave72_chunk722
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:00:05.549524+00:00
-- url     : https://prove2.me/theorems/fa761cfc-aba9-5d4d-8e2f-208e65f4162c
-- title:
--   Syracuse 15-step descent, wave 72 chunk 722 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 72 chunk 722 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_78.hex_ae.Def_syracuseSevenMod32New32Step18Wave72Chunk722Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave72_chunk722 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave72Chunk722Classes) :
    syracuseStep^[19] n < n := by sorry
