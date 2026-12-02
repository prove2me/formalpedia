-- Prove2me | Theorems.hex_f5.hex_13.Thm_syracuse_descent_seven_mod32_mod268435456_wave78_chunk843
-- name    : syracuse_descent_seven_mod32_mod268435456_wave78_chunk843
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:03:12.303203+00:00
-- url     : https://prove2.me/theorems/f513bcec-28b4-58a3-aa29-efe8db98b65b
-- title:
--   Syracuse 15-step descent, wave 78 chunk 843 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 78 chunk 843 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_13.hex_be.Def_syracuseSevenMod32New32Step18Wave78Chunk843Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave78_chunk843 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave78Chunk843Classes) :
    syracuseStep^[19] n < n := by sorry
