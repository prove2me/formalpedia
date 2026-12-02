-- Prove2me | Theorems.hex_dc.hex_7c.Thm_syracuse_descent_seven_mod32_mod268435456_wave59_chunk470
-- name    : syracuse_descent_seven_mod32_mod268435456_wave59_chunk470
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:40:54.159752+00:00
-- url     : https://prove2.me/theorems/dc7c4304-42aa-5d31-a126-50f6ea3423af
-- title:
--   Syracuse 15-step descent, wave 59 chunk 470 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 59 chunk 470 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bf.hex_12.Def_syracuseSevenMod32New32Step18Wave59Chunk470Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave59_chunk470 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave59Chunk470Classes) :
    syracuseStep^[19] n < n := by sorry
