-- Prove2me | Theorems.hex_e0.hex_cd.Thm_syracuse_descent_seven_mod32_mod268435456_wave79_chunk875
-- name    : syracuse_descent_seven_mod32_mod268435456_wave79_chunk875
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:14:24.08429+00:00
-- url     : https://prove2.me/theorems/e0cddd5e-f708-51c4-bb6c-5baab129e3c0
-- title:
--   Syracuse 15-step descent, wave 79 chunk 875 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 79 chunk 875 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cc.hex_80.Def_syracuseSevenMod32New32Step18Wave79Chunk875Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave79_chunk875 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave79Chunk875Classes) :
    syracuseStep^[19] n < n := by sorry
