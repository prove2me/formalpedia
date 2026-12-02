-- Prove2me | Theorems.hex_e7.hex_31.Thm_syracuse_descent_seven_mod32_mod268435456_wave77_chunk824
-- name    : syracuse_descent_seven_mod32_mod268435456_wave77_chunk824
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:52:32.933072+00:00
-- url     : https://prove2.me/theorems/e731c7af-fe59-503f-8f26-981a12c83b16
-- title:
--   Syracuse 15-step descent, wave 77 chunk 824 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 77 chunk 824 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_db.hex_2e.Def_syracuseSevenMod32New32Step18Wave77Chunk824Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave77_chunk824 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave77Chunk824Classes) :
    syracuseStep^[19] n < n := by sorry
