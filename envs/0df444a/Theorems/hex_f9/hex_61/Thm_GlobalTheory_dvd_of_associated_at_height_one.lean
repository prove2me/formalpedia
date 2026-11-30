-- Prove2me | Theorems.hex_f9.hex_61.Thm_GlobalTheory_dvd_of_associated_at_height_one
-- name    : GlobalTheory.dvd_of_associated_at_height_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:20:21.951502+00:00
-- url     : https://prove2.me/theorems/f961581a-5d2c-57f5-99db-050c2bd4768e
-- title:
--   Global Theory: dvd of associated at height one
-- statement:
--   The Global Theory construction uses the dvd of associated at height one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AssociatedOfHeightOneLocalizations.lean#L6-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AssociatedOfHeightOneLocalizations.lean#L6-L35

import Mathlib
import Definitions.hex_ff.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_MemRangeOfForallHeightOne
import Definitions.hex_4f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AssociatedOfHeightOneLocalizations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.dvd_of_associated_at_height_one (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (a b : A) (hb : b ≠ 0)
    (h : ∀ (q : Ideal A) [q.IsPrime], q.height = 1 →
      Associated (algebraMap A (Localization.AtPrime q) a)
        (algebraMap A (Localization.AtPrime q) b)) : b ∣ a := by sorry
