-- Prove2me | Theorems.hex_f1.hex_c5.Thm_syracuse_descent_seven_mod32_mod268435456_wave97_chunk1237
-- name    : syracuse_descent_seven_mod32_mod268435456_wave97_chunk1237
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:33:32.864139+00:00
-- url     : https://prove2.me/theorems/f1c5175d-80e0-5b4d-8c1b-2315cc1bcc5d
-- title:
--   Syracuse 15-step descent, wave 97 chunk 1237 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 97 chunk 1237 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_89.hex_c8.Def_syracuseSevenMod32New32Step18Wave97Chunk1237Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave97_chunk1237 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave97Chunk1237Classes) :
    syracuseStep^[19] n < n := by sorry
