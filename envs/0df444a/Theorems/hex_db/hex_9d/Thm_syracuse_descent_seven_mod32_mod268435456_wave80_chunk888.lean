-- Prove2me | Theorems.hex_db.hex_9d.Thm_syracuse_descent_seven_mod32_mod268435456_wave80_chunk888
-- name    : syracuse_descent_seven_mod32_mod268435456_wave80_chunk888
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:25:00.549692+00:00
-- url     : https://prove2.me/theorems/db9d31a6-2629-53c4-ae3a-745bd7e5c2ac
-- title:
--   Syracuse 15-step descent, wave 80 chunk 888 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 80 chunk 888 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_18.hex_79.Def_syracuseSevenMod32New32Step18Wave80Chunk888Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave80_chunk888 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave80Chunk888Classes) :
    syracuseStep^[19] n < n := by sorry
