-- Prove2me | Theorems.hex_f6.hex_08.Thm_GlobalTheory_TateCoker_delta_surjective
-- name    : GlobalTheory.TateCoker.delta_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:43:52.047634+00:00
-- url     : https://prove2.me/theorems/f60874d1-f018-5d2c-a52e-6f02030f8bb6
-- title:
--   Tate Coker: delta surjective
-- statement:
--   The Tate Coker construction uses the delta surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateModuleMapCokerCardEqKerTorsionCard.lean#L110-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateModuleMapCokerCardEqKerTorsionCard.lean#L110-L122

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_8d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleLevelSurjectiveOfDivisible
import Definitions.hex_77.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleMapCokerCardEqKerTorsionCard
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TateCoker
variable {l : ℕ} [hl : Fact l.Prime] {M N : Type} [CommGroup M] [CommGroup N] (φ : M →* N)
variable {φ}
variable (hs : Function.Surjective φ) [Finite φ.ker]
include hs

theorem GlobalTheory.TateCoker.delta_surjective (hd : ∀ x : M, ∃ y, y ^ l = x) : Function.Surjective (delta (l := l) hs) := by sorry
