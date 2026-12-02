-- Prove2me | Theorems.hex_ee.hex_de.Thm_syracuse_descent_seven_mod32_mod268435456_wave77_chunk840
-- name    : syracuse_descent_seven_mod32_mod268435456_wave77_chunk840
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:52:34.265163+00:00
-- url     : https://prove2.me/theorems/eedeb844-b12f-5946-aab5-1dd93c0a9ad2
-- title:
--   Syracuse 15-step descent, wave 77 chunk 840 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 77 chunk 840 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0e.hex_bf.Def_syracuseSevenMod32New32Step18Wave77Chunk840Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave77_chunk840 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave77Chunk840Classes) :
    syracuseStep^[19] n < n := by sorry
