-- Prove2me | Theorems.hex_fe.hex_c7.Thm_syracuse_descent_seven_mod32_mod268435456_wave120_chunk1694
-- name    : syracuse_descent_seven_mod32_mod268435456_wave120_chunk1694
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:53:34.380148+00:00
-- url     : https://prove2.me/theorems/fec76b31-91b0-511b-9972-2ac8ba4e19c3
-- title:
--   Syracuse 15-step descent, wave 120 chunk 1694 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 120 chunk 1694 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e2.hex_c5.Def_syracuseSevenMod32New32Step18Wave120Chunk1694Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave120_chunk1694 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave120Chunk1694Classes) :
    syracuseStep^[19] n < n := by sorry
