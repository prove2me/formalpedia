-- Prove2me | Theorems.hex_eb.hex_4a.Thm_syracuse_descent_seven_mod32_mod268435456_wave43_chunk150
-- name    : syracuse_descent_seven_mod32_mod268435456_wave43_chunk150
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:50:32.608125+00:00
-- url     : https://prove2.me/theorems/eb4ab66e-76ac-5781-85f6-338fc0f524bc
-- title:
--   Syracuse 15-step descent, wave 43 chunk 150 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 43 chunk 150 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f9.hex_22.Def_syracuseSevenMod32New32Step18Wave43Chunk150Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave43_chunk150 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave43Chunk150Classes) :
    syracuseStep^[19] n < n := by sorry
