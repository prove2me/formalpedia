-- Prove2me | Theorems.hex_e1.hex_74.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RestrictionPoints_resMap_ne_zero_of_inv_f46cea1d3eb1
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RestrictionPoints_resMap_ne_zero_of_inv_f46cea1d3eb1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:06:01.546368+00:00
-- url     : https://prove2.me/theorems/e174ccc2-e63d-5a72-84de-fbcf4370883d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Restriction Points res Map ne zero of inv f46cea1d3eb1: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Re
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Restriction Points res Map ne zero of inv f46cea1d3eb1 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Restriction Points res Map ne zero of inv f46cea1d3eb1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionPoints.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionPoints.lean#L29-L33

import Mathlib
import Definitions.hex_43.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OfParts
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Definitions.hex_b1.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionPoints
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
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts modVec resImage residue ResField)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RestrictionPoints
variable {S : Type*} [CommRing S] {Ω : Type*} [Field Ω] [Algebra S Ω] {K : Type} {ι : K → Type}
variable (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (p : Ideal (chartRingOver S y c)) [p.IsPrime]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RestrictionPoints_resMap_ne_zero_of_inv_f46cea1d3eb1 {x : Ω} (hx : x ∈ locIn (chartRingOver S y c) p) (hx0 : x ≠ 0)
    (hxi : x⁻¹ ∈ locIn (chartRingOver S y c) p) : resMap y c p ⟨x, hx⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«RestrictionPoints».«resMap_ne_zero_of_inv» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RestrictionPoints_resMap_ne_zero_of_inv_f46cea1d3eb1
