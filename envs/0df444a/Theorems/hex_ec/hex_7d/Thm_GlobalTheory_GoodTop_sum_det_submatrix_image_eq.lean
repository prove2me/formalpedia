-- Prove2me | Theorems.hex_ec.hex_7d.Thm_GlobalTheory_GoodTop_sum_det_submatrix_image_eq
-- name    : GlobalTheory.GoodTop.sum_det_submatrix_image_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T18:55:03.857352+00:00
-- url     : https://prove2.me/theorems/ec7dae4d-6cfb-5ec2-a1f9-c0b58cebe538
-- title:
--   Good Top: sum det submatrix image eq
-- statement:
--   The Good Top construction uses the sum det submatrix image eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorialMulCoeffCharpolyRevNegEqSum.lean#L8-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorialMulCoeffCharpolyRevNegEqSum.lean#L8-L48

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_2e.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorialMulCoeffCharpolyRevNegEqSum
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix
open GlobalTheory GlobalTheory.GoodTop

theorem GlobalTheory.GoodTop.sum_det_submatrix_image_eq {A : Type} [CommRing A] {r : Type} [Fintype r] [DecidableEq r]
    (M : Matrix r r A) (n : ℕ) (s : Finset r) (hs : s.card = n) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin n → r => Finset.univ.image p = s),
      (M.submatrix p p).det =
    (n.factorial : A) * (M.submatrix (Subtype.val : s → r) (Subtype.val : s → r)).det := by sorry
