-- Prove2me | Theorems.hex_e5.hex_5c.Thm_syracuse_descent_seven_mod32_mod268435456_wave43_chunk141
-- name    : syracuse_descent_seven_mod32_mod268435456_wave43_chunk141
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:50:32.277631+00:00
-- url     : https://prove2.me/theorems/e55cb62b-af7d-538a-9433-068298578d08
-- title:
--   Syracuse 15-step descent, wave 43 chunk 141 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 43 chunk 141 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6c.hex_ed.Def_syracuseSevenMod32New32Step18Wave43Chunk141Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave43_chunk141 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave43Chunk141Classes) :
    syracuseStep^[19] n < n := by sorry
