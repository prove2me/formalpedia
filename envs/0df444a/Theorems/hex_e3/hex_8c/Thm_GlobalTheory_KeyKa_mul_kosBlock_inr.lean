-- Prove2me | Theorems.hex_e3.hex_8c.Thm_GlobalTheory_KeyKa_mul_kosBlock_inr
-- name    : GlobalTheory.KeyKa.mul_kosBlock_inr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T17:49:55.806244+00:00
-- url     : https://prove2.me/theorems/e38ca93b-cff4-4c8b-a4ab-02dd89aaa557
-- title:
--   Key Ka: mul kos Block inr
-- statement:
--   The Key Ka construction uses the mul kos Block inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KosBlockMulKosD.lean#L118-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KosBlockMulKosD.lean#L118-L122

import Mathlib
import Definitions.hex_cd.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_DegProd
import Definitions.hex_63.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubmatrixMulOfSupport
import Definitions.hex_5c.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAA
import Definitions.hex_bf.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KosBlockMulKosD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KeyKa
open GlobalTheory GlobalTheory.KeyKa
variable {R : Type} [CommRing R] {g d : ℕ} {N : ℕ → ℕ}

theorem GlobalTheory.KeyKa.mul_kosBlock_inr (C : ∀ j, Matrix (Fin (N j)) (Fin (N j)) R) (P : Matrix (Fin d) (Fin d) R)
    (D : Matrix (KIx g d N) (KIx g d N) R) (a : Fin d) (q : KIx g d N) :
    (D * kosBlock C P : Matrix (KIx g d N) (KIx g d N) R) q (.inr a) = ∑ c, D q (.inr c) * P c a := by sorry
