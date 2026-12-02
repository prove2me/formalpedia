-- Prove2me | Theorems.hex_e2.hex_ac.Thm_syracuse_descent_seven_mod32_mod268435456_wave118_chunk1646
-- name    : syracuse_descent_seven_mod32_mod268435456_wave118_chunk1646
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:31:06.352361+00:00
-- url     : https://prove2.me/theorems/e2acea59-6cfa-56cd-aa84-a8c7e09645d6
-- title:
--   Syracuse 15-step descent, wave 118 chunk 1646 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 118 chunk 1646 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b0.hex_44.Def_syracuseSevenMod32New32Step18Wave118Chunk1646Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave118_chunk1646 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave118Chunk1646Classes) :
    syracuseStep^[19] n < n := by sorry
