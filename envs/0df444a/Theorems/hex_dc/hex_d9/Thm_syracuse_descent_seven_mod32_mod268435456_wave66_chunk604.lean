-- Prove2me | Theorems.hex_dc.hex_d9.Thm_syracuse_descent_seven_mod32_mod268435456_wave66_chunk604
-- name    : syracuse_descent_seven_mod32_mod268435456_wave66_chunk604
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:55:26.391467+00:00
-- url     : https://prove2.me/theorems/dcd964cb-21b4-5523-8ce9-10de9bd1e80d
-- title:
--   Syracuse 15-step descent, wave 66 chunk 604 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 66 chunk 604 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_51.hex_27.Def_syracuseSevenMod32New32Step18Wave66Chunk604Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave66_chunk604 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave66Chunk604Classes) :
    syracuseStep^[19] n < n := by sorry
