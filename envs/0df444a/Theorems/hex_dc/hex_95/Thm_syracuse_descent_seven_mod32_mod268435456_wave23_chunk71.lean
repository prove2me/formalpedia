-- Prove2me | Theorems.hex_dc.hex_95.Thm_syracuse_descent_seven_mod32_mod268435456_wave23_chunk71
-- name    : syracuse_descent_seven_mod32_mod268435456_wave23_chunk71
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:16:45.910441+00:00
-- url     : https://prove2.me/theorems/dc95afad-2001-51cf-9647-93378fa03aee
-- title:
--   Syracuse 15-step descent, wave 23 chunk 71 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 23 chunk 71 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_19.hex_dc.Def_syracuseSevenMod32New30Step14Wave23Chunk71Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave23_chunk71 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave23Chunk71Classes) :
    syracuseStep^[15] n < n := by sorry
