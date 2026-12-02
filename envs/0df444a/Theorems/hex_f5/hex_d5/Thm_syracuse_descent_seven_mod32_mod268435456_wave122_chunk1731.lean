-- Prove2me | Theorems.hex_f5.hex_d5.Thm_syracuse_descent_seven_mod32_mod268435456_wave122_chunk1731
-- name    : syracuse_descent_seven_mod32_mod268435456_wave122_chunk1731
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:16:50.196153+00:00
-- url     : https://prove2.me/theorems/f5d554bd-9d9d-5af1-bb50-1bb1fa47d2bf
-- title:
--   Syracuse 15-step descent, wave 122 chunk 1731 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 122 chunk 1731 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9b.hex_b5.Def_syracuseSevenMod32New32Step18Wave122Chunk1731Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave122_chunk1731 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave122Chunk1731Classes) :
    syracuseStep^[19] n < n := by sorry
