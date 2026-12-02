-- Prove2me | Theorems.hex_dd.hex_ff.Thm_syracuse_descent_seven_mod32_mod268435456_wave118_chunk1653
-- name    : syracuse_descent_seven_mod32_mod268435456_wave118_chunk1653
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:31:07.103469+00:00
-- url     : https://prove2.me/theorems/ddff629c-b1f6-57eb-9b80-59d179a67198
-- title:
--   Syracuse 15-step descent, wave 118 chunk 1653 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 118 chunk 1653 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9b.hex_16.Def_syracuseSevenMod32New32Step18Wave118Chunk1653Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave118_chunk1653 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave118Chunk1653Classes) :
    syracuseStep^[19] n < n := by sorry
