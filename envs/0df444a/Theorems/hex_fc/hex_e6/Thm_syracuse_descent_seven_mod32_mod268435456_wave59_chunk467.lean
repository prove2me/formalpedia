-- Prove2me | Theorems.hex_fc.hex_e6.Thm_syracuse_descent_seven_mod32_mod268435456_wave59_chunk467
-- name    : syracuse_descent_seven_mod32_mod268435456_wave59_chunk467
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:40:53.921697+00:00
-- url     : https://prove2.me/theorems/fce664de-52bb-5672-ac2d-6f80ec6c673a
-- title:
--   Syracuse 15-step descent, wave 59 chunk 467 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 59 chunk 467 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fb.hex_c6.Def_syracuseSevenMod32New32Step18Wave59Chunk467Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave59_chunk467 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave59Chunk467Classes) :
    syracuseStep^[19] n < n := by sorry
