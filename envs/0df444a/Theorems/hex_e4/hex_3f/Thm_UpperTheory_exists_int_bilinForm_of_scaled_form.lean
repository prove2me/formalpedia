-- Prove2me | Theorems.hex_e4.hex_3f.Thm_UpperTheory_exists_int_bilinForm_of_scaled_form
-- name    : UpperTheory.exists_int_bilinForm_of_scaled_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:50:12.472731+00:00
-- url     : https://prove2.me/theorems/e43f6519-201d-5d32-bf7b-0cab35f5917f
-- title:
--   Upper Theory: exists int bilin Form of scaled form
-- statement:
--   The Upper Theory construction uses the exists int bilin Form of scaled form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ExistsIntBilinFormOfScaledForm.lean#L7-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ExistsIntBilinFormOfScaledForm.lean#L7-L33

import Definitions.hex_50.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitSys
import Definitions.hex_50.hex_56.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ScaledFormDenEqOneOnLattice
import Definitions.hex_0e.hex_f2.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsIntBilinFormOfScaledForm
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo UpperTheory.Gal.W2.Wit
open scoped TensorProduct

theorem UpperTheory.exists_int_bilinForm_of_scaled_form :
    ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (X : UpperTheory.Gal.W2.Wit.Sys D), ∃ E : LinearMap.BilinForm ℤ X.lat, ∀ u w : X.lat, ((E u w : ℤ) : ℚ) = X.s * X.B (u : VQ D) (w : VQ D) := by sorry
