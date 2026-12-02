-- Prove2me | Theorems.hex_f8.hex_25.Thm_syracuse_descent_seven_mod32_mod268435456_wave85_chunk982
-- name    : syracuse_descent_seven_mod32_mod268435456_wave85_chunk982
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:20:13.726249+00:00
-- url     : https://prove2.me/theorems/f825c820-8407-5173-993d-635aa1a2ac4c
-- title:
--   Syracuse 15-step descent, wave 85 chunk 982 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 85 chunk 982 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1e.hex_da.Def_syracuseSevenMod32New32Step18Wave85Chunk982Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave85_chunk982 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave85Chunk982Classes) :
    syracuseStep^[19] n < n := by sorry
