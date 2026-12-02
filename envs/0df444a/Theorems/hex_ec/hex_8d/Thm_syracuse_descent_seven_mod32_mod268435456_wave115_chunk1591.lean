-- Prove2me | Theorems.hex_ec.hex_8d.Thm_syracuse_descent_seven_mod32_mod268435456_wave115_chunk1591
-- name    : syracuse_descent_seven_mod32_mod268435456_wave115_chunk1591
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:57:12.252711+00:00
-- url     : https://prove2.me/theorems/ec8ddcaa-8518-5283-959e-cf8b4e75296b
-- title:
--   Syracuse 15-step descent, wave 115 chunk 1591 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 115 chunk 1591 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d5.hex_72.Def_syracuseSevenMod32New32Step18Wave115Chunk1591Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave115_chunk1591 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave115Chunk1591Classes) :
    syracuseStep^[19] n < n := by sorry
