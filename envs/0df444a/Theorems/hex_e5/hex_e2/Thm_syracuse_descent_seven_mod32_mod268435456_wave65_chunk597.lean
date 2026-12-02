-- Prove2me | Theorems.hex_e5.hex_e2.Thm_syracuse_descent_seven_mod32_mod268435456_wave65_chunk597
-- name    : syracuse_descent_seven_mod32_mod268435456_wave65_chunk597
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:44:21.90752+00:00
-- url     : https://prove2.me/theorems/e5e27ada-2692-505e-b9d0-283867435040
-- title:
--   Syracuse 15-step descent, wave 65 chunk 597 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 65 chunk 597 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_61.hex_53.Def_syracuseSevenMod32New32Step18Wave65Chunk597Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave65_chunk597 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave65Chunk597Classes) :
    syracuseStep^[19] n < n := by sorry
