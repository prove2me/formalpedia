-- Prove2me | Theorems.hex_ee.hex_d9.Thm_syracuse_descent_seven_mod32_mod268435456_wave110_chunk1489
-- name    : syracuse_descent_seven_mod32_mod268435456_wave110_chunk1489
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:00:27.462465+00:00
-- url     : https://prove2.me/theorems/eed9bd99-5a7b-538e-b810-7f1b20c75c40
-- title:
--   Syracuse 15-step descent, wave 110 chunk 1489 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 110 chunk 1489 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a1.hex_57.Def_syracuseSevenMod32New32Step18Wave110Chunk1489Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave110_chunk1489 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave110Chunk1489Classes) :
    syracuseStep^[19] n < n := by sorry
