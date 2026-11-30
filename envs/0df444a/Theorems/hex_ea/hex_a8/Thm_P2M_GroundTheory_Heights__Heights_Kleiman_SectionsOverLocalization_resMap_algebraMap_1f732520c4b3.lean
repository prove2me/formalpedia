-- Prove2me | Theorems.hex_ea.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resMap_algebraMap_1f732520c4b3
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resMap_algebraMap_1f732520c4b3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:17:21.160956+00:00
-- url     : https://prove2.me/theorems/eaa8b62d-9192-51a7-bea4-fba2463b9ba2
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization res Map algebra Map 1f732520c4b3: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization res Map algebra Map 1f73
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization res Map algebra Map 1f732520c4b3 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization res Map algebra Map 1f732520c4b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CoeNeZeroOfNotMem.lean#L158-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CoeNeZeroOfNotMem.lean#L158-L162

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn)
noncomputable section
variable {S : Type*} [CommRing S] {Ω : Type*} [Field Ω] [Algebra S Ω] {K : Type} {ι : K → Type}
  (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (p : Ideal (chartRingOver S y c)) [hp : p.IsPrime]
open IndefiniteRowSideFullHecke.Kleiman2 (ResField residue resImage)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resMap_algebraMap_1f732520c4b3 (s : S) (h : algebraMap S Ω s ∈ locIn (chartRingOver S y c) p) :
    resMap y c p ⟨algebraMap S Ω s, h⟩ = algebraMap S (ResField S y c p) s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«resMap_algebraMap» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resMap_algebraMap_1f732520c4b3
