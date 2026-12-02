-- Prove2me | Theorems.hex_ee.hex_40.Thm_syracuse_descent_seven_mod32_mod268435456_wave66_chunk615
-- name    : syracuse_descent_seven_mod32_mod268435456_wave66_chunk615
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:55:27.168291+00:00
-- url     : https://prove2.me/theorems/ee407071-4fed-5769-a4b9-f3c351bcbaaa
-- title:
--   Syracuse 15-step descent, wave 66 chunk 615 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 66 chunk 615 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6d.hex_93.Def_syracuseSevenMod32New32Step18Wave66Chunk615Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave66_chunk615 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave66Chunk615Classes) :
    syracuseStep^[19] n < n := by sorry
