-- Prove2me | Theorems.hex_fa.hex_fb.Thm_syracuse_descent_seven_mod32_mod268435456_wave56_chunk406
-- name    : syracuse_descent_seven_mod32_mod268435456_wave56_chunk406
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:08:39.976827+00:00
-- url     : https://prove2.me/theorems/fafb2bdb-eea8-5218-949c-993a97a90b51
-- title:
--   Syracuse 15-step descent, wave 56 chunk 406 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 56 chunk 406 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fb.hex_67.Def_syracuseSevenMod32New32Step18Wave56Chunk406Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave56_chunk406 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave56Chunk406Classes) :
    syracuseStep^[19] n < n := by sorry
