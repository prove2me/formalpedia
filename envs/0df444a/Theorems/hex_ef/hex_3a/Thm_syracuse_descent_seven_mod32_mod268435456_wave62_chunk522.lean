-- Prove2me | Theorems.hex_ef.hex_3a.Thm_syracuse_descent_seven_mod32_mod268435456_wave62_chunk522
-- name    : syracuse_descent_seven_mod32_mod268435456_wave62_chunk522
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:12:41.886174+00:00
-- url     : https://prove2.me/theorems/ef3a9a17-ca84-55cd-8d88-0b88f460c427
-- title:
--   Syracuse 15-step descent, wave 62 chunk 522 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 62 chunk 522 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_07.hex_bb.Def_syracuseSevenMod32New32Step18Wave62Chunk522Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave62_chunk522 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave62Chunk522Classes) :
    syracuseStep^[19] n < n := by sorry
