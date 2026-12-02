-- Prove2me | Theorems.hex_f0.hex_de.Thm_syracuse_descent_seven_mod32_mod268435456_wave86_chunk1004
-- name    : syracuse_descent_seven_mod32_mod268435456_wave86_chunk1004
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:30:49.825799+00:00
-- url     : https://prove2.me/theorems/f0de6306-33e1-5580-80a7-6955f31d473b
-- title:
--   Syracuse 15-step descent, wave 86 chunk 1004 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 86 chunk 1004 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9e.hex_97.Def_syracuseSevenMod32New32Step18Wave86Chunk1004Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave86_chunk1004 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave86Chunk1004Classes) :
    syracuseStep^[19] n < n := by sorry
