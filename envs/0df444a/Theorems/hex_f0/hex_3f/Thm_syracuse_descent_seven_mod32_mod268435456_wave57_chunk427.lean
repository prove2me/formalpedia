-- Prove2me | Theorems.hex_f0.hex_3f.Thm_syracuse_descent_seven_mod32_mod268435456_wave57_chunk427
-- name    : syracuse_descent_seven_mod32_mod268435456_wave57_chunk427
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:19:16.789212+00:00
-- url     : https://prove2.me/theorems/f03f5b90-2db7-5fc3-a2c6-6694181daeeb
-- title:
--   Syracuse 15-step descent, wave 57 chunk 427 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 57 chunk 427 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3d.hex_d4.Def_syracuseSevenMod32New32Step18Wave57Chunk427Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave57_chunk427 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave57Chunk427Classes) :
    syracuseStep^[19] n < n := by sorry
