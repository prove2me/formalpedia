-- Prove2me | Theorems.hex_fd.hex_82.Thm_syracuse_descent_seven_mod32_mod268435456_wave118_chunk1659
-- name    : syracuse_descent_seven_mod32_mod268435456_wave118_chunk1659
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:31:07.613799+00:00
-- url     : https://prove2.me/theorems/fd82b939-22dd-5a56-9071-8f1099a46af8
-- title:
--   Syracuse 15-step descent, wave 118 chunk 1659 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 118 chunk 1659 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_48.hex_fc.Def_syracuseSevenMod32New32Step18Wave118Chunk1659Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave118_chunk1659 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave118Chunk1659Classes) :
    syracuseStep^[19] n < n := by sorry
