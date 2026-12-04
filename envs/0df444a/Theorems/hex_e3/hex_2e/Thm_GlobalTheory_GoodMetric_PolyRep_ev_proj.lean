-- Prove2me | Theorems.hex_e3.hex_2e.Thm_GlobalTheory_GoodMetric_PolyRep_ev_proj
-- name    : GlobalTheory.GoodMetric.PolyRep.ev_proj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:03:44.822737+00:00
-- url     : https://prove2.me/theorems/e32e44d8-419c-51bf-87f9-f4b42916736b
-- title:
--   Poly Rep: ev proj
-- statement:
--   The Poly Rep construction uses the ev proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PolyRep.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PolyRep.lean#L45-L47

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_7d.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PolyRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagBundle
open scoped Matrix
open GlobalTheory GlobalTheory.GoodMetric
variable {ι : Type} {m : ι → ℕ}
open GlobalTheory.GoodMetric.PolyRep

theorem GlobalTheory.GoodMetric.PolyRep.ev_proj (τ : ι) {R : Type} [CommRing R] (A : Mat m R) : (proj m τ).ev A = A τ := by sorry
