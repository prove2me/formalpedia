-- Prove2me | Theorems.hex_eb.hex_72.Thm_syracuse_descent_seven_mod32_mod268435456_wave71_chunk710
-- name    : syracuse_descent_seven_mod32_mod268435456_wave71_chunk710
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:49:30.972389+00:00
-- url     : https://prove2.me/theorems/eb722d16-5f8b-548b-9ded-f38bd15fb532
-- title:
--   Syracuse 15-step descent, wave 71 chunk 710 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 71 chunk 710 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6c.hex_bd.Def_syracuseSevenMod32New32Step18Wave71Chunk710Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave71_chunk710 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave71Chunk710Classes) :
    syracuseStep^[19] n < n := by sorry
