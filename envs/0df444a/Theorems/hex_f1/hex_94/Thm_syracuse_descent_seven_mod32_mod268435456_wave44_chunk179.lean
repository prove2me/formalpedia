-- Prove2me | Theorems.hex_f1.hex_94.Thm_syracuse_descent_seven_mod32_mod268435456_wave44_chunk179
-- name    : syracuse_descent_seven_mod32_mod268435456_wave44_chunk179
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:01:07.02976+00:00
-- url     : https://prove2.me/theorems/f19432b2-dcf6-5034-8e03-e6de033ca374
-- title:
--   Syracuse 15-step descent, wave 44 chunk 179 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 44 chunk 179 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8e.hex_bb.Def_syracuseSevenMod32New32Step18Wave44Chunk179Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave44_chunk179 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave44Chunk179Classes) :
    syracuseStep^[19] n < n := by sorry
