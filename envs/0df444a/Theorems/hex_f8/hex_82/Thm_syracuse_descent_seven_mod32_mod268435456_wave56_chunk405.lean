-- Prove2me | Theorems.hex_f8.hex_82.Thm_syracuse_descent_seven_mod32_mod268435456_wave56_chunk405
-- name    : syracuse_descent_seven_mod32_mod268435456_wave56_chunk405
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:08:39.970437+00:00
-- url     : https://prove2.me/theorems/f882a30a-b165-5d26-8656-1c1e9348ce2e
-- title:
--   Syracuse 15-step descent, wave 56 chunk 405 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 56 chunk 405 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_08.hex_5a.Def_syracuseSevenMod32New32Step18Wave56Chunk405Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave56_chunk405 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave56Chunk405Classes) :
    syracuseStep^[19] n < n := by sorry
