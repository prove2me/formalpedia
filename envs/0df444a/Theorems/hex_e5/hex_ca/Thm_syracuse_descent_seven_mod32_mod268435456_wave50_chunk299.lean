-- Prove2me | Theorems.hex_e5.hex_ca.Thm_syracuse_descent_seven_mod32_mod268435456_wave50_chunk299
-- name    : syracuse_descent_seven_mod32_mod268435456_wave50_chunk299
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:03:51.654599+00:00
-- url     : https://prove2.me/theorems/e5ca49db-0de2-5058-a9ca-1e216a8a9dee
-- title:
--   Syracuse 15-step descent, wave 50 chunk 299 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 50 chunk 299 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c4.hex_b2.Def_syracuseSevenMod32New32Step18Wave50Chunk299Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave50_chunk299 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave50Chunk299Classes) :
    syracuseStep^[19] n < n := by sorry
