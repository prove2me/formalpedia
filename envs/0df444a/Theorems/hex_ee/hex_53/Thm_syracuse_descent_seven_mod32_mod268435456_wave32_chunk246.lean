-- Prove2me | Theorems.hex_ee.hex_53.Thm_syracuse_descent_seven_mod32_mod268435456_wave32_chunk246
-- name    : syracuse_descent_seven_mod32_mod268435456_wave32_chunk246
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:48:54.824153+00:00
-- url     : https://prove2.me/theorems/ee532ec5-cebe-5baa-b0d9-81a327dcf4e4
-- title:
--   Syracuse 15-step descent, wave 32 chunk 246 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 32 chunk 246 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bd.hex_3f.Def_syracuseSevenMod32New30Step14Wave32Chunk246Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave32_chunk246 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave32Chunk246Classes) :
    syracuseStep^[15] n < n := by sorry
