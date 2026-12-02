-- Prove2me | Theorems.hex_eb.hex_ea.Thm_syracuse_descent_seven_mod32_mod268435456_wave97_chunk1233
-- name    : syracuse_descent_seven_mod32_mod268435456_wave97_chunk1233
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:33:31.288335+00:00
-- url     : https://prove2.me/theorems/ebeae0e0-1a69-5a03-b922-069e9e89821f
-- title:
--   Syracuse 15-step descent, wave 97 chunk 1233 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 97 chunk 1233 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2d.hex_e0.Def_syracuseSevenMod32New32Step18Wave97Chunk1233Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave97_chunk1233 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave97Chunk1233Classes) :
    syracuseStep^[19] n < n := by sorry
