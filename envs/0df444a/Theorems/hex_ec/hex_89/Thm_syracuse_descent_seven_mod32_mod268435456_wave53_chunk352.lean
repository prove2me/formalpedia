-- Prove2me | Theorems.hex_ec.hex_89.Thm_syracuse_descent_seven_mod32_mod268435456_wave53_chunk352
-- name    : syracuse_descent_seven_mod32_mod268435456_wave53_chunk352
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:37:17.379976+00:00
-- url     : https://prove2.me/theorems/ec89ae53-179b-588a-9880-a99cb0d3b413
-- title:
--   Syracuse 15-step descent, wave 53 chunk 352 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 53 chunk 352 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_31.hex_d3.Def_syracuseSevenMod32New32Step18Wave53Chunk352Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave53_chunk352 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave53Chunk352Classes) :
    syracuseStep^[19] n < n := by sorry
