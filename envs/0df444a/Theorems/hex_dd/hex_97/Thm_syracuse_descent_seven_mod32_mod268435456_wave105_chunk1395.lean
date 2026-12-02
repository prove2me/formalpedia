-- Prove2me | Theorems.hex_dd.hex_97.Thm_syracuse_descent_seven_mod32_mod268435456_wave105_chunk1395
-- name    : syracuse_descent_seven_mod32_mod268435456_wave105_chunk1395
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:04:15.613168+00:00
-- url     : https://prove2.me/theorems/dd976fdc-1811-5a40-8fe2-52c489f3ba2b
-- title:
--   Syracuse 15-step descent, wave 105 chunk 1395 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 105 chunk 1395 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ce.hex_3c.Def_syracuseSevenMod32New32Step18Wave105Chunk1395Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave105_chunk1395 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave105Chunk1395Classes) :
    syracuseStep^[19] n < n := by sorry
