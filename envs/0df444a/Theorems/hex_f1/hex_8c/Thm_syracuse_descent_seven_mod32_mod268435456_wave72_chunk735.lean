-- Prove2me | Theorems.hex_f1.hex_8c.Thm_syracuse_descent_seven_mod32_mod268435456_wave72_chunk735
-- name    : syracuse_descent_seven_mod32_mod268435456_wave72_chunk735
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:00:06.591412+00:00
-- url     : https://prove2.me/theorems/f18c77ba-b599-52dd-997a-685515371d47
-- title:
--   Syracuse 15-step descent, wave 72 chunk 735 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 72 chunk 735 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7b.hex_ae.Def_syracuseSevenMod32New32Step18Wave72Chunk735Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave72_chunk735 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave72Chunk735Classes) :
    syracuseStep^[19] n < n := by sorry
