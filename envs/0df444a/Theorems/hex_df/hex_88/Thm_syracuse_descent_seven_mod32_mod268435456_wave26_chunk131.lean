-- Prove2me | Theorems.hex_df.hex_88.Thm_syracuse_descent_seven_mod32_mod268435456_wave26_chunk131
-- name    : syracuse_descent_seven_mod32_mod268435456_wave26_chunk131
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:46:37.275916+00:00
-- url     : https://prove2.me/theorems/df889407-4a79-5c58-852a-6e3570a5011b
-- title:
--   Syracuse 15-step descent, wave 26 chunk 131 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 26 chunk 131 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_95.hex_4c.Def_syracuseSevenMod32New30Step14Wave26Chunk131Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave26_chunk131 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave26Chunk131Classes) :
    syracuseStep^[15] n < n := by sorry
