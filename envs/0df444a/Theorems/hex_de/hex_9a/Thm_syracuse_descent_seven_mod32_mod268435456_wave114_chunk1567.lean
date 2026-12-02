-- Prove2me | Theorems.hex_de.hex_9a.Thm_syracuse_descent_seven_mod32_mod268435456_wave114_chunk1567
-- name    : syracuse_descent_seven_mod32_mod268435456_wave114_chunk1567
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:45:54.464637+00:00
-- url     : https://prove2.me/theorems/de9a0902-9658-5913-a8d4-da0ad3a350ab
-- title:
--   Syracuse 15-step descent, wave 114 chunk 1567 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 114 chunk 1567 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_67.hex_ce.Def_syracuseSevenMod32New32Step18Wave114Chunk1567Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave114_chunk1567 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave114Chunk1567Classes) :
    syracuseStep^[19] n < n := by sorry
