-- Prove2me | Theorems.hex_e8.hex_c3.Thm_GlobalTheory_LiftSys_Coh_surjective_spMap_of_sq
-- name    : GlobalTheory.LiftSys.Coh.surjective_spMap_of_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T06:18:29.320286+00:00
-- url     : https://prove2.me/theorems/e8c31f99-071b-5ae0-9929-3fd01468b06f
-- title:
--   Coh: surjective sp Map of sq
-- statement:
--   The Coh construction uses the surjective sp Map of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeCohomologyIsoPresentedCrystal.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeCohomologyIsoPresentedCrystal.lean#L17-L26

import Mathlib
import Definitions.hex_67.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SurjectiveOfIsPullbackSqZero
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_c0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCohomologyIsoPresentedCrystal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.LiftSys GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open Opposite
open GlobalTheory GlobalTheory.LiftSys GlobalTheory.LiftSys.Coh

theorem GlobalTheory.LiftSys.Coh.surjective_spMap_of_sq {A A₀ : Type} [CommRing A] [CommRing A₀] (f : A →+* A₀)
    (hf : Function.Surjective f) (hk : ∀ a, f a = 0 → a ^ 2 = 0) : Surjective (spMap f) := by sorry
