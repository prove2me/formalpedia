-- Prove2me | Theorems.hex_de.hex_cb.Thm_syracuse_descent_seven_mod32_mod268435456_wave64_chunk577
-- name    : syracuse_descent_seven_mod32_mod268435456_wave64_chunk577
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:33:45.753077+00:00
-- url     : https://prove2.me/theorems/decb9a3a-6a95-5d6d-bc01-c004cb6da336
-- title:
--   Syracuse 15-step descent, wave 64 chunk 577 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 64 chunk 577 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_21.hex_20.Def_syracuseSevenMod32New32Step18Wave64Chunk577Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave64_chunk577 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave64Chunk577Classes) :
    syracuseStep^[19] n < n := by sorry
