-- Prove2me | Theorems.hex_ff.hex_87.Thm_syracuse_descent_seven_mod32_mod268435456_wave31_chunk236
-- name    : syracuse_descent_seven_mod32_mod268435456_wave31_chunk236
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:38:07.081439+00:00
-- url     : https://prove2.me/theorems/ff876b3c-0a27-51bb-93be-0dd65f07b1ee
-- title:
--   Syracuse 15-step descent, wave 31 chunk 236 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 31 chunk 236 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3c.hex_da.Def_syracuseSevenMod32New30Step14Wave31Chunk236Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave31_chunk236 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave31Chunk236Classes) :
    syracuseStep^[15] n < n := by sorry
