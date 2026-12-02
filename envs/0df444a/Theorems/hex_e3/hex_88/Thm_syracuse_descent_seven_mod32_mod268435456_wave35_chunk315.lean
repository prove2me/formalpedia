-- Prove2me | Theorems.hex_e3.hex_88.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk315
-- name    : syracuse_descent_seven_mod32_mod268435456_wave35_chunk315
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:22:26.577426+00:00
-- url     : https://prove2.me/theorems/e388f7cb-10d1-5a06-be3e-5b38b0680f5e
-- title:
--   Syracuse 15-step descent, wave 35 chunk 315 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 35 chunk 315 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_71.hex_68.Def_syracuseSevenMod32New30Step14Wave35Chunk315Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave35_chunk315 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk315Classes) :
    syracuseStep^[15] n < n := by sorry
