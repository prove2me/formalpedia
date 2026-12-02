-- Prove2me | Theorems.hex_db.hex_9a.Thm_syracuse_descent_seven_mod32_mod268435456_wave24_chunk85
-- name    : syracuse_descent_seven_mod32_mod268435456_wave24_chunk85
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:26:34.093244+00:00
-- url     : https://prove2.me/theorems/db9a9633-b194-56d2-b8e1-1a013263dfdf
-- title:
--   Syracuse 15-step descent, wave 24 chunk 85 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 24 chunk 85 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a5.hex_76.Def_syracuseSevenMod32New30Step14Wave24Chunk85Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave24_chunk85 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave24Chunk85Classes) :
    syracuseStep^[15] n < n := by sorry
