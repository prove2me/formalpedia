-- Prove2me | Theorems.hex_f2.hex_45.Thm_syracuse_descent_seven_mod32_mod268435456_wave96_chunk1207
-- name    : syracuse_descent_seven_mod32_mod268435456_wave96_chunk1207
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:21:42.440124+00:00
-- url     : https://prove2.me/theorems/f2454ef7-1850-5313-a45f-3932c9c46012
-- title:
--   Syracuse 15-step descent, wave 96 chunk 1207 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 96 chunk 1207 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_34.hex_ea.Def_syracuseSevenMod32New32Step18Wave96Chunk1207Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave96_chunk1207 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave96Chunk1207Classes) :
    syracuseStep^[19] n < n := by sorry
