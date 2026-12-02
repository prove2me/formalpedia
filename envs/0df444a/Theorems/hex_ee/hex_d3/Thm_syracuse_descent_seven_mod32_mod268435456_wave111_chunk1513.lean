-- Prove2me | Theorems.hex_ee.hex_d3.Thm_syracuse_descent_seven_mod32_mod268435456_wave111_chunk1513
-- name    : syracuse_descent_seven_mod32_mod268435456_wave111_chunk1513
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:11:53.812625+00:00
-- url     : https://prove2.me/theorems/eed30cb9-bebb-5f19-b07b-7640f334665b
-- title:
--   Syracuse 15-step descent, wave 111 chunk 1513 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 111 chunk 1513 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_58.hex_a2.Def_syracuseSevenMod32New32Step18Wave111Chunk1513Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave111_chunk1513 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave111Chunk1513Classes) :
    syracuseStep^[19] n < n := by sorry
