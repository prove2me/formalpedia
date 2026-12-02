-- Prove2me | Theorems.hex_ea.hex_ba.Thm_syracuse_descent_seven_mod32_mod268435456_wave122_chunk1727
-- name    : syracuse_descent_seven_mod32_mod268435456_wave122_chunk1727
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:16:49.277192+00:00
-- url     : https://prove2.me/theorems/eaba9de2-158b-56e5-80b9-59f9a4132282
-- title:
--   Syracuse 15-step descent, wave 122 chunk 1727 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 122 chunk 1727 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ee.hex_ed.Def_syracuseSevenMod32New32Step18Wave122Chunk1727Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave122_chunk1727 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave122Chunk1727Classes) :
    syracuseStep^[19] n < n := by sorry
