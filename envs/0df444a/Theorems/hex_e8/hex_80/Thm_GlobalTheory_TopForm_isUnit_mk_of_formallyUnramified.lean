-- Prove2me | Theorems.hex_e8.hex_80.Thm_GlobalTheory_TopForm_isUnit_mk_of_formallyUnramified
-- name    : GlobalTheory.TopForm.isUnit_mk_of_formallyUnramified
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:43:46.230519+00:00
-- url     : https://prove2.me/theorems/e880741c-bbfc-4877-8f39-72a8113867fb
-- title:
--   Top Form: is Unit mk of formally Unramified
-- statement:
--   The Top Form construction uses the is Unit mk of formally Unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsUnitMkOfFormallyUnramified.lean#L24-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsUnitMkOfFormallyUnramified.lean#L24-L89

import Mathlib
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory
open GlobalTheory.TopForm
open LB
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {D : ℕ}

theorem GlobalTheory.TopForm.isUnit_mk_of_formallyUnramified {k A : Type*} [CommRing k] [CommRing A] {α : k →+* A}
    {D : ℕ} {ω : Forms α D} (hω : IsFreeGen A ω) (f : Fin D → A) {J : A} (hJ : J • ω = dForm α f)
    (hu : ((Ideal.Quotient.mk (Ideal.span (Set.range f))).comp α).FormallyUnramified) :
    IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range f)) J) := by sorry
