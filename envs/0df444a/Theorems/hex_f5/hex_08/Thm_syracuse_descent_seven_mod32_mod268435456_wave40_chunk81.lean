-- Prove2me | Theorems.hex_f5.hex_08.Thm_syracuse_descent_seven_mod32_mod268435456_wave40_chunk81
-- name    : syracuse_descent_seven_mod32_mod268435456_wave40_chunk81
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:19:44.513542+00:00
-- url     : https://prove2.me/theorems/f508fd66-4a4c-55ce-9478-a9de75441916
-- title:
--   Syracuse 15-step descent, wave 40 chunk 81 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 40 chunk 81 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fc.hex_f7.Def_syracuseSevenMod32New32Step18Wave40Chunk81Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave40_chunk81 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave40Chunk81Classes) :
    syracuseStep^[19] n < n := by sorry
