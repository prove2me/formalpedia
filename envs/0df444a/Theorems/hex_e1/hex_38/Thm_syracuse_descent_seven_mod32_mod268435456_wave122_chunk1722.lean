-- Prove2me | Theorems.hex_e1.hex_38.Thm_syracuse_descent_seven_mod32_mod268435456_wave122_chunk1722
-- name    : syracuse_descent_seven_mod32_mod268435456_wave122_chunk1722
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:16:49.260908+00:00
-- url     : https://prove2.me/theorems/e13807d2-4e09-5aa9-a553-c37c61ce7dca
-- title:
--   Syracuse 15-step descent, wave 122 chunk 1722 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 122 chunk 1722 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d5.hex_6a.Def_syracuseSevenMod32New32Step18Wave122Chunk1722Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave122_chunk1722 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave122Chunk1722Classes) :
    syracuseStep^[19] n < n := by sorry
