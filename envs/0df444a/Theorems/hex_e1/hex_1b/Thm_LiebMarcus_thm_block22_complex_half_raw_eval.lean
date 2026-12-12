-- Prove2me | Theorems.hex_e1.hex_1b.Thm_LiebMarcus_thm_block22_complex_half_raw_eval
-- name    : LiebMarcus.thm_block22_complex_half_raw_eval
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:37:28.7011+00:00
-- url     : https://prove2.me/theorems/e11b1bc1-a5fd-5154-a2ec-e347be97827a
-- title:
--   Thm block22 complex half raw eval: Exact raw 4x4 matrix permanent verification of complex (2, 2) orthogonal-phase family over Z[i]:
-- statement:
--   Exact raw 4x4 matrix permanent verification of complex (2, 2) orthogonal-phase family over Z[i]:
--       Delta_{2,2} = 512 = (1/2) * 32^2 = (1/2) * ||B||_F^4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LiebMarcus.thm_block22_complex_half_raw_eval` from `lean/LiebMarcusStability.lean` (`ARR-2026-2QFNHA1BMR8MTBCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope", AIRR.SCIENCE record ARR-2026-2QFNHA1BMR8MTBCX, https://airr.science/papers/ARR-2026-2QFNHA1BMR8MTBCX/ — lean/LiebMarcusStability.lean#L979-L995

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem LiebMarcus.thm_block22_complex_half_raw_eval :
    let z5 : GInt := ⟨5, 0⟩
    let z3 : GInt := ⟨3, 0⟩
    let b11 : GInt := ⟨2, -2⟩
    let b12 : GInt := ⟨2, 2⟩
    let b21 : GInt := ⟨-2, -2⟩
    let b22 : GInt := ⟨-2, 2⟩
    let H : List (List GInt) :=
      [ [z5, z3, b11, b12],
        [z3, z5, b21, b22],
        [GInt.conj b11, GInt.conj b21, z5, z3],
        [GInt.conj b12, GInt.conj b22, z3, z5] ]
    let pH := permGInt H
    pH.im = 0 ∧ pH.re - 34 * 34 = 512 ∧ 2 * (pH.re - 34 * 34) = 32 * 32 := by sorry
