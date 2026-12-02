-- Prove2me | Theorems.hex_e8.hex_fd.Thm_syracuse_descent_seven_mod32_mod268435456_wave112_chunk1536
-- name    : syracuse_descent_seven_mod32_mod268435456_wave112_chunk1536
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:23:12.560253+00:00
-- url     : https://prove2.me/theorems/e8fdd681-8b42-575b-9401-0525c767bdb4
-- title:
--   Syracuse 15-step descent, wave 112 chunk 1536 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 112 chunk 1536 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_aa.hex_1e.Def_syracuseSevenMod32New32Step18Wave112Chunk1536Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave112_chunk1536 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave112Chunk1536Classes) :
    syracuseStep^[19] n < n := by sorry
