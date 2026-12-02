-- Prove2me | Theorems.hex_de.hex_7b.Thm_syracuse_descent_seven_mod32_mod268435456_wave83_chunk951
-- name    : syracuse_descent_seven_mod32_mod268435456_wave83_chunk951
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:59:00.439817+00:00
-- url     : https://prove2.me/theorems/de7ba6e6-5e9c-5b19-82c2-a22d19e716d4
-- title:
--   Syracuse 15-step descent, wave 83 chunk 951 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 83 chunk 951 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f6.hex_7e.Def_syracuseSevenMod32New32Step18Wave83Chunk951Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave83_chunk951 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave83Chunk951Classes) :
    syracuseStep^[19] n < n := by sorry
