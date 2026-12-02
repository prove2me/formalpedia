-- Prove2me | Theorems.hex_ee.hex_04.Thm_syracuse_descent_seven_mod32_mod268435456_wave28_chunk169
-- name    : syracuse_descent_seven_mod32_mod268435456_wave28_chunk169
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:06:39.379421+00:00
-- url     : https://prove2.me/theorems/ee041f98-f785-5eea-af98-8fb2837592ab
-- title:
--   Syracuse 15-step descent, wave 28 chunk 169 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 28 chunk 169 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5a.hex_5a.Def_syracuseSevenMod32New30Step14Wave28Chunk169Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave28_chunk169 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave28Chunk169Classes) :
    syracuseStep^[15] n < n := by sorry
