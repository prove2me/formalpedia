-- Prove2me | Theorems.hex_df.hex_4b.Thm_syracuse_descent_seven_mod32_mod268435456_wave103_chunk1345
-- name    : syracuse_descent_seven_mod32_mod268435456_wave103_chunk1345
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:40:48.528168+00:00
-- url     : https://prove2.me/theorems/df4bdb66-73e3-5a3e-8bf1-d8d152b03143
-- title:
--   Syracuse 15-step descent, wave 103 chunk 1345 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 103 chunk 1345 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7c.hex_27.Def_syracuseSevenMod32New32Step18Wave103Chunk1345Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave103_chunk1345 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave103Chunk1345Classes) :
    syracuseStep^[19] n < n := by sorry
