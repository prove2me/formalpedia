-- Prove2me | Theorems.hex_f1.hex_7c.Thm_Nikodym_LowerBound_lineRes_mem_degreeLT
-- name    : Nikodym.LowerBound.lineRes_mem_degreeLT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:43:49.083956+00:00
-- url     : https://prove2.me/theorems/f17ca659-af16-5d86-84c9-7dbc5103bccd
-- title:
--   Lower Bound: line Res mem degree LT
-- statement:
--   Blueprint F04: `res_{b,v}` maps `P_{d,≤t}` into the polynomials of degree `< t + 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L164-L170
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L164-L170

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem Nikodym.LowerBound.lineRes_mem_degreeLT {t : ℕ} {f : MvPolynomial (Fin d) K}
    (hf : f ∈ restrictTotalDegree (Fin d) K t) :
    lineRes b v f ∈ Polynomial.degreeLT K (t + 1) := by sorry
