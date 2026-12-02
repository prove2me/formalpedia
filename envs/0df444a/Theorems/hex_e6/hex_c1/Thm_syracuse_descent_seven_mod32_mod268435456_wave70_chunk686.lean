-- Prove2me | Theorems.hex_e6.hex_c1.Thm_syracuse_descent_seven_mod32_mod268435456_wave70_chunk686
-- name    : syracuse_descent_seven_mod32_mod268435456_wave70_chunk686
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:37:58.4336+00:00
-- url     : https://prove2.me/theorems/e6c19b21-3a27-5cba-9a0d-78f8e520e0e7
-- title:
--   Syracuse 15-step descent, wave 70 chunk 686 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 70 chunk 686 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d1.hex_bb.Def_syracuseSevenMod32New32Step18Wave70Chunk686Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave70_chunk686 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave70Chunk686Classes) :
    syracuseStep^[19] n < n := by sorry
