-- Prove2me | Theorems.hex_f4.hex_bf.Thm_GlobalTheory_T_isClosedImmersion_fibreOverPointToBaseChange
-- name    : GlobalTheory.T.isClosedImmersion_fibreOverPointToBaseChange
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T10:13:03.745426+00:00
-- url     : https://prove2.me/theorems/f4bf03c9-fcf7-5cb7-9359-66f8938550ba
-- title:
--   T: is Closed Immersion fibre Over Point To Base Change
-- statement:
--   The T construction uses the is Closed Immersion fibre Over Point To Base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedImmersionFibreOverPointToBaseChangeStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedImmersionFibreOverPointToBaseChangeStatement.lean#L10-L11

import Mathlib
import Definitions.hex_85.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionFibreOverPointToBaseChange
import Mathlib
import Definitions.hex_26.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcR
import Definitions.hex_e7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionFibreOverPointToBaseChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isClosedImmersion_fibreOverPointToBaseChange : ∀ {R : Type} [CommRing R] (A : Over (Sp R)) {T : Over (Sp R)} {V : Type} [CommRing V] (φ : Sp V ⟶ T.left) {H : Over (Sp R)} (h : H ⟶ A ⊗ T), IsClosedImmersion h.left → IsClosedImmersion (GlobalTheory.TwistFlat.kerι A φ h).left := by sorry
