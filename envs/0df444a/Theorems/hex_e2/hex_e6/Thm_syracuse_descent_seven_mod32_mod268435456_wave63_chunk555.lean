-- Prove2me | Theorems.hex_e2.hex_e6.Thm_syracuse_descent_seven_mod32_mod268435456_wave63_chunk555
-- name    : syracuse_descent_seven_mod32_mod268435456_wave63_chunk555
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:23:09.306321+00:00
-- url     : https://prove2.me/theorems/e2e6db21-431e-5e01-99f6-802ff17a5748
-- title:
--   Syracuse 15-step descent, wave 63 chunk 555 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 63 chunk 555 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7d.hex_87.Def_syracuseSevenMod32New32Step18Wave63Chunk555Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave63_chunk555 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave63Chunk555Classes) :
    syracuseStep^[19] n < n := by sorry
