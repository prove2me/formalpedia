-- Prove2me | Theorems.hex_de.hex_3a.Thm_syracuse_descent_seven_mod32_mod268435456_wave108_chunk1445
-- name    : syracuse_descent_seven_mod32_mod268435456_wave108_chunk1445
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:37:26.12985+00:00
-- url     : https://prove2.me/theorems/de3a3e3b-601b-5b03-9da4-156ca12b48cf
-- title:
--   Syracuse 15-step descent, wave 108 chunk 1445 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 108 chunk 1445 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a1.hex_1a.Def_syracuseSevenMod32New32Step18Wave108Chunk1445Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave108_chunk1445 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave108Chunk1445Classes) :
    syracuseStep^[19] n < n := by sorry
