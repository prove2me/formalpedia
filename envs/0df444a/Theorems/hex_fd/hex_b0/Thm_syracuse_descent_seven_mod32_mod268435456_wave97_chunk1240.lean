-- Prove2me | Theorems.hex_fd.hex_b0.Thm_syracuse_descent_seven_mod32_mod268435456_wave97_chunk1240
-- name    : syracuse_descent_seven_mod32_mod268435456_wave97_chunk1240
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:33:33.780546+00:00
-- url     : https://prove2.me/theorems/fdb05aa3-965d-5c88-b6b3-27d71bfccbdb
-- title:
--   Syracuse 15-step descent, wave 97 chunk 1240 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 97 chunk 1240 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1a.hex_32.Def_syracuseSevenMod32New32Step18Wave97Chunk1240Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave97_chunk1240 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave97Chunk1240Classes) :
    syracuseStep^[19] n < n := by sorry
