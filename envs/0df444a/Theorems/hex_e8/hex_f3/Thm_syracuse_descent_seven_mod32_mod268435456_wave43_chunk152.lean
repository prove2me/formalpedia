-- Prove2me | Theorems.hex_e8.hex_f3.Thm_syracuse_descent_seven_mod32_mod268435456_wave43_chunk152
-- name    : syracuse_descent_seven_mod32_mod268435456_wave43_chunk152
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:50:33.046309+00:00
-- url     : https://prove2.me/theorems/e8f397fc-01a2-522d-9270-d44f5f46cd9f
-- title:
--   Syracuse 15-step descent, wave 43 chunk 152 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 43 chunk 152 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_51.hex_1e.Def_syracuseSevenMod32New32Step18Wave43Chunk152Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave43_chunk152 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave43Chunk152Classes) :
    syracuseStep^[19] n < n := by sorry
