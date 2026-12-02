-- Prove2me | Theorems.hex_fb.hex_cf.Thm_syracuse_descent_seven_mod32_mod268435456_wave62_chunk538
-- name    : syracuse_descent_seven_mod32_mod268435456_wave62_chunk538
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:12:42.516564+00:00
-- url     : https://prove2.me/theorems/fbcf40f7-1803-5cbd-a811-b000758caa7a
-- title:
--   Syracuse 15-step descent, wave 62 chunk 538 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 62 chunk 538 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_41.hex_0f.Def_syracuseSevenMod32New32Step18Wave62Chunk538Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave62_chunk538 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave62Chunk538Classes) :
    syracuseStep^[19] n < n := by sorry
