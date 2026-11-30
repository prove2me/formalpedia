-- Prove2me | Theorems.hex_e2.hex_6e.Thm_GlobalTheory_isPullback_opens_inf
-- name    : GlobalTheory.isPullback_opens_inf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:15:37.902143+00:00
-- url     : https://prove2.me/theorems/e26e053e-129a-5620-9162-10e482715d2d
-- title:
--   Global Theory: is Pullback opens inf
-- statement:
--   The Global Theory construction uses the is Pullback opens inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinitePartLePreimageOfClosedFibreSubset.lean#L294-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinitePartLePreimageOfClosedFibreSubset.lean#L294-L320

import Mathlib
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_64.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGrpObjOfFlatClosed
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open IsLocalRing TensorProduct CategoryTheory Limits AlgebraicGeometry
universe u
variable {R : CommRingCat.{u}} [HenselianLocalRing R] {P X Y Z : Scheme.{u}}

theorem GlobalTheory.isPullback_opens_inf {a : X ⟶ Z} {b : Y ⟶ Z} {p : P ⟶ X} {q : P ⟶ Y}
    (H : IsPullback p q a b) (U : X.Opens) (V : Y.Opens) (W : P.Opens)
    (hW : W = p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V) :
    IsPullback (p.resLE U W (hW.trans_le inf_le_left)) (q.resLE V W (hW.trans_le inf_le_right))
      (U.ι ≫ a) (V.ι ≫ b) := by sorry
