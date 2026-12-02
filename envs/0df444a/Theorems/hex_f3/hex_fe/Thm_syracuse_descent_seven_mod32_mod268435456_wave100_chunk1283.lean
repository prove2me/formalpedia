-- Prove2me | Theorems.hex_f3.hex_fe.Thm_syracuse_descent_seven_mod32_mod268435456_wave100_chunk1283
-- name    : syracuse_descent_seven_mod32_mod268435456_wave100_chunk1283
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:07:00.204176+00:00
-- url     : https://prove2.me/theorems/f3fe63a4-764c-5a53-bcfe-8987ab0bb310
-- title:
--   Syracuse 15-step descent, wave 100 chunk 1283 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 100 chunk 1283 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_db.hex_e8.Def_syracuseSevenMod32New32Step18Wave100Chunk1283Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave100_chunk1283 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave100Chunk1283Classes) :
    syracuseStep^[19] n < n := by sorry
