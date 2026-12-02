-- Prove2me | Theorems.hex_e5.hex_3b.Thm_syracuse_descent_seven_mod32_mod268435456_step15_small08
-- name    : syracuse_descent_seven_mod32_mod268435456_step15_small08
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:36:13.11913+00:00
-- url     : https://prove2.me/theorems/e53b531b-0b40-57d9-b90c-7445fc132b32
-- title:
--   Syracuse 15-step descent on small chunk 8 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in small chunk 8 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7a.hex_77.Def_syracuseSevenMod32New28Step14Small08Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_step15_small08 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Small08Classes) :
    syracuseStep^[15] n < n := by sorry
