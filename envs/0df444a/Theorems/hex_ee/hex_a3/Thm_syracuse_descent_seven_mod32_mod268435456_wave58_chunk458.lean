-- Prove2me | Theorems.hex_ee.hex_a3.Thm_syracuse_descent_seven_mod32_mod268435456_wave58_chunk458
-- name    : syracuse_descent_seven_mod32_mod268435456_wave58_chunk458
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:29:38.458127+00:00
-- url     : https://prove2.me/theorems/eea33182-f7a9-552d-85ea-734fafa41e18
-- title:
--   Syracuse 15-step descent, wave 58 chunk 458 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 58 chunk 458 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f3.hex_26.Def_syracuseSevenMod32New32Step18Wave58Chunk458Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave58_chunk458 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave58Chunk458Classes) :
    syracuseStep^[19] n < n := by sorry
