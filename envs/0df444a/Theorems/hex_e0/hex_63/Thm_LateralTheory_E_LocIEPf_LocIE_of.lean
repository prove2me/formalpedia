-- Prove2me | Theorems.hex_e0.hex_63.Thm_LateralTheory_E_LocIEPf_LocIE_of
-- name    : LateralTheory.E.LocIEPf.LocIE_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T15:40:49.365077+00:00
-- url     : https://prove2.me/theorems/e063c718-4028-5739-9795-d36646510a95
-- title:
--   Loc IEPf: Loc IE of
-- statement:
--   The Loc IEPf construction uses the Loc IE of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocIEPf.lean#L121-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocIEPf.lean#L121-L129

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Definitions.hex_71.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LocIEPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.LocIEPf
variable {A : Type} [CommRing A]
variable (S : Submonoid A)
variable (B : Type) [CommRing B] [Algebra A B] [IsLocalization S B]

theorem LateralTheory.E.LocIEPf.LocIE_of : LateralTheory.E.t_E3Cut.LocIE := by sorry
