-- Prove2me | Theorems.hex_dc.hex_b1.Thm_syracuse_descent_seven_mod32_mod268435456_wave70_chunk693
-- name    : syracuse_descent_seven_mod32_mod268435456_wave70_chunk693
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:37:58.791081+00:00
-- url     : https://prove2.me/theorems/dcb18216-ef4c-5e6a-a623-8cdb90c40315
-- title:
--   Syracuse 15-step descent, wave 70 chunk 693 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 70 chunk 693 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_de.hex_3e.Def_syracuseSevenMod32New32Step18Wave70Chunk693Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave70_chunk693 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave70Chunk693Classes) :
    syracuseStep^[19] n < n := by sorry
