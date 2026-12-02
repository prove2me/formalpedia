-- Prove2me | Theorems.hex_ee.hex_24.Thm_syracuse_descent_seven_mod32_mod268435456_step15_small05
-- name    : syracuse_descent_seven_mod32_mod268435456_step15_small05
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:35:36.830101+00:00
-- url     : https://prove2.me/theorems/ee242a87-ded6-55b5-a6d8-1789b699877c
-- title:
--   Syracuse 15-step descent on small chunk 5 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in small chunk 5 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0b.hex_96.Def_syracuseSevenMod32New28Step14Small05Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_step15_small05 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Small05Classes) :
    syracuseStep^[15] n < n := by sorry
