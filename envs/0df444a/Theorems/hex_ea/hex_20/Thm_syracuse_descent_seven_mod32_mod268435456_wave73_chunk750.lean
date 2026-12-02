-- Prove2me | Theorems.hex_ea.hex_20.Thm_syracuse_descent_seven_mod32_mod268435456_wave73_chunk750
-- name    : syracuse_descent_seven_mod32_mod268435456_wave73_chunk750
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:10:39.5867+00:00
-- url     : https://prove2.me/theorems/ea209965-8273-5846-8dde-d3f25817aa7b
-- title:
--   Syracuse 15-step descent, wave 73 chunk 750 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 73 chunk 750 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9b.hex_40.Def_syracuseSevenMod32New32Step18Wave73Chunk750Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave73_chunk750 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave73Chunk750Classes) :
    syracuseStep^[19] n < n := by sorry
