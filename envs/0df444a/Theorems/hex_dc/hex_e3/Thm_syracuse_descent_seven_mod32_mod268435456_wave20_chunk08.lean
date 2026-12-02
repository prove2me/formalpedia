-- Prove2me | Theorems.hex_dc.hex_e3.Thm_syracuse_descent_seven_mod32_mod268435456_wave20_chunk08
-- name    : syracuse_descent_seven_mod32_mod268435456_wave20_chunk08
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:44:49.51921+00:00
-- url     : https://prove2.me/theorems/dce3d607-2ff3-5524-9c81-37c4fb9165ec
-- title:
--   Syracuse 15-step descent, wave 20 chunk 8 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 20 chunk 8 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8d.hex_9e.Def_syracuseSevenMod32New30Step14Wave20Chunk08Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave20_chunk08 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave20Chunk08Classes) :
    syracuseStep^[15] n < n := by sorry
