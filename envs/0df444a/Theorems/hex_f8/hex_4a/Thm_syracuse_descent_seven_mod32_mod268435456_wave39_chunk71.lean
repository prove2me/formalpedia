-- Prove2me | Theorems.hex_f8.hex_4a.Thm_syracuse_descent_seven_mod32_mod268435456_wave39_chunk71
-- name    : syracuse_descent_seven_mod32_mod268435456_wave39_chunk71
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:08:51.105395+00:00
-- url     : https://prove2.me/theorems/f84a569a-128c-5a1f-9eef-f13a9294ddcd
-- title:
--   Syracuse 15-step descent, wave 39 chunk 71 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 39 chunk 71 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_41.hex_aa.Def_syracuseSevenMod32New32Step18Wave39Chunk71Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave39_chunk71 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave39Chunk71Classes) :
    syracuseStep^[19] n < n := by sorry
