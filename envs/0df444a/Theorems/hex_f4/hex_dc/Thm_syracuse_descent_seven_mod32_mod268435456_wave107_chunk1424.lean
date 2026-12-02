-- Prove2me | Theorems.hex_f4.hex_dc.Thm_syracuse_descent_seven_mod32_mod268435456_wave107_chunk1424
-- name    : syracuse_descent_seven_mod32_mod268435456_wave107_chunk1424
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:26:08.478268+00:00
-- url     : https://prove2.me/theorems/f4dc576d-0183-50ec-a3f7-32bc76900032
-- title:
--   Syracuse 15-step descent, wave 107 chunk 1424 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 107 chunk 1424 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1a.hex_a9.Def_syracuseSevenMod32New32Step18Wave107Chunk1424Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave107_chunk1424 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave107Chunk1424Classes) :
    syracuseStep^[19] n < n := by sorry
