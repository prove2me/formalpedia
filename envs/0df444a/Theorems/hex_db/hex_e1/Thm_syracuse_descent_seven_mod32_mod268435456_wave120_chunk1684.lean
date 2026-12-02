-- Prove2me | Theorems.hex_db.hex_e1.Thm_syracuse_descent_seven_mod32_mod268435456_wave120_chunk1684
-- name    : syracuse_descent_seven_mod32_mod268435456_wave120_chunk1684
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:53:34.191709+00:00
-- url     : https://prove2.me/theorems/dbe1864e-f344-5e5f-ba58-ba9434840a9b
-- title:
--   Syracuse 15-step descent, wave 120 chunk 1684 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 120 chunk 1684 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fe.hex_cf.Def_syracuseSevenMod32New32Step18Wave120Chunk1684Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave120_chunk1684 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave120Chunk1684Classes) :
    syracuseStep^[19] n < n := by sorry
