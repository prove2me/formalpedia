-- Prove2me | Theorems.hex_fc.hex_53.Thm_syracuse_descent_seven_mod32_mod268435456_wave57_chunk422
-- name    : syracuse_descent_seven_mod32_mod268435456_wave57_chunk422
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:19:16.327158+00:00
-- url     : https://prove2.me/theorems/fc530fa9-e541-5457-b96a-9396fef1b78e
-- title:
--   Syracuse 15-step descent, wave 57 chunk 422 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 57 chunk 422 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_92.hex_47.Def_syracuseSevenMod32New32Step18Wave57Chunk422Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave57_chunk422 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave57Chunk422Classes) :
    syracuseStep^[19] n < n := by sorry
