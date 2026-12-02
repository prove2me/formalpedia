-- Prove2me | Theorems.hex_fe.hex_a9.Thm_syracuse_descent_seven_mod32_mod268435456_wave22_chunk55
-- name    : syracuse_descent_seven_mod32_mod268435456_wave22_chunk55
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:06:55.478132+00:00
-- url     : https://prove2.me/theorems/fea9cebf-a72d-5e69-959c-840b6992b0ba
-- title:
--   Syracuse 15-step descent, wave 22 chunk 55 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 22 chunk 55 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_db.hex_97.Def_syracuseSevenMod32New30Step14Wave22Chunk55Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave22_chunk55 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave22Chunk55Classes) :
    syracuseStep^[15] n < n := by sorry
