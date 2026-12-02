-- Prove2me | Theorems.hex_f7.hex_84.Thm_syracuse_descent_seven_mod32_mod268435456_wave120_chunk1697
-- name    : syracuse_descent_seven_mod32_mod268435456_wave120_chunk1697
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:53:34.999594+00:00
-- url     : https://prove2.me/theorems/f7846ee4-8cf1-5f35-b042-1429eb220c77
-- title:
--   Syracuse 15-step descent, wave 120 chunk 1697 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 120 chunk 1697 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6b.hex_97.Def_syracuseSevenMod32New32Step18Wave120Chunk1697Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave120_chunk1697 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave120Chunk1697Classes) :
    syracuseStep^[19] n < n := by sorry
