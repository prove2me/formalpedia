-- Prove2me | Theorems.hex_f1.hex_22.Thm_syracuse_descent_seven_mod32_mod268435456_wave37_chunk26
-- name    : syracuse_descent_seven_mod32_mod268435456_wave37_chunk26
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:48:07.988838+00:00
-- url     : https://prove2.me/theorems/f122a7a5-fd36-5663-b456-07d6a05a3f1c
-- title:
--   Syracuse 15-step descent, wave 37 chunk 26 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 37 chunk 26 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ae.hex_10.Def_syracuseSevenMod32New32Step18Wave37Chunk26Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave37_chunk26 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave37Chunk26Classes) :
    syracuseStep^[19] n < n := by sorry
