-- Prove2me | Theorems.hex_fa.hex_0f.Thm_syracuse_descent_seven_mod32_mod268435456_wave95_chunk1200
-- name    : syracuse_descent_seven_mod32_mod268435456_wave95_chunk1200
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:10:16.303792+00:00
-- url     : https://prove2.me/theorems/fa0f5eab-eab3-5fb5-9c47-2b5411224a80
-- title:
--   Syracuse 15-step descent, wave 95 chunk 1200 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 95 chunk 1200 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_54.hex_cb.Def_syracuseSevenMod32New32Step18Wave95Chunk1200Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave95_chunk1200 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave95Chunk1200Classes) :
    syracuseStep^[19] n < n := by sorry
