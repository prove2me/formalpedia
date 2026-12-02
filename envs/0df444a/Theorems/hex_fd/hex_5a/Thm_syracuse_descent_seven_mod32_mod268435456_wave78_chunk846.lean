-- Prove2me | Theorems.hex_fd.hex_5a.Thm_syracuse_descent_seven_mod32_mod268435456_wave78_chunk846
-- name    : syracuse_descent_seven_mod32_mod268435456_wave78_chunk846
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:03:12.890243+00:00
-- url     : https://prove2.me/theorems/fd5a9a30-4cf6-5567-99ee-93b9a5e26c37
-- title:
--   Syracuse 15-step descent, wave 78 chunk 846 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 78 chunk 846 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_83.hex_27.Def_syracuseSevenMod32New32Step18Wave78Chunk846Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave78_chunk846 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave78Chunk846Classes) :
    syracuseStep^[19] n < n := by sorry
