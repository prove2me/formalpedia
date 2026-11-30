-- Prove2me | Theorems.hex_f2.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_resEquiv_8da9cecd427e
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_resEquiv_8da9cecd427e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:42:15.035885+00:00
-- url     : https://prove2.me/theorems/f2d463b8-efec-5602-a0c3-b2177a1338b8
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists res Equiv 8da9cecd427e: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists res Equiv 8da9cecd42
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists res Equiv 8da9cecd427e construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists res Equiv 8da9cecd427e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionSame.lean#L87-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionSame.lean#L87-L104

import Mathlib
import Definitions.hex_7b.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsFurther
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Definitions.hex_1b.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionSame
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
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts SameModel modVec resImage ResField)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_resEquiv_8da9cecd427e {S : Type} [CommRing S] {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type}
    {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω) (y' : (Σ k, ι' k) → Ω)
    (c : ∀ k, ι k) (p : Ideal (chartRingOver S y c)) [p.IsPrime]
    (c' : ∀ k, ι' k) (p' : Ideal (chartRingOver S y' c')) [p'.IsPrime]
    (hloc : locIn (chartRingOver S y' c') p' = locIn (chartRingOver S y c) p) :
    ∃ φ : ResField S y c p ≃ₐ[S] ResField S y' c' p',
      ∀ u, φ (resMap y c p u) = resMap y' c' p' (RingEquiv.subringCongr hloc.symm u) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«exists_resEquiv» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_resEquiv_8da9cecd427e
