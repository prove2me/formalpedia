-- Prove2me | Theorems.hex_e1.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_exists_ratio_eq_div_f96ca149d1d5
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_exists_ratio_eq_div_f96ca149d1d5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:21.786929+00:00
-- url     : https://prove2.me/theorems/e1ef637f-b0b7-5077-9289-f775e953fe52
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Dim exists ratio eq div f96ca149d1d5: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Speci
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Dim exists ratio eq div f96ca149d1d5 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Dim exists ratio eq div f96ca149d1d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialCurvesDim.lean#L208-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialCurvesDim.lean#L208-L303

import Mathlib
import Definitions.hex_00.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailLast
import Definitions.hex_7f.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TrdegEqOfLeOfIsAlgebraic
import Definitions.hex_a5.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelGenericPoint
import Definitions.hex_08.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialCurvesDim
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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesDim
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {K : Type} [Fintype K] {ι : K → Type}
  {Ω : Type} [Field Ω] [Algebra O Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_exists_ratio_eq_div_f96ca149d1d5 (y : (Σ k, ι k) → Ω) (k₀ : K) (hy : IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase O y k₀)
    (W : Ideal (NumbersDVR.MRing ι (IsLocalRing.ResidueField O))) [W.IsPrime]
    (hW : NumbersDVR.specialIdeal (mIdealOver O y) ≤ W) (c : ∀ k, ι k)
    (hyc : ∀ k, y ⟨k, c k⟩ ≠ 0) (hwc : ∀ k, ModelGenericPoint.genPt W ⟨k, c k⟩ ≠ 0) (p : Σ k, ι k) :
    ∃ a b : FractionRing (NumbersDVR.MRing ι (IsLocalRing.ResidueField O) ⧸ W),
      a ∈ Algebra.adjoin (IsLocalRing.ResidueField O)
        (Set.range fun l : ι k₀ => ModelGenericPoint.genPt W ⟨k₀, l⟩ / ModelGenericPoint.genPt W ⟨k₀, c k₀⟩) ∧
      b ∈ Algebra.adjoin (IsLocalRing.ResidueField O)
        (Set.range fun l : ι k₀ => ModelGenericPoint.genPt W ⟨k₀, l⟩ / ModelGenericPoint.genPt W ⟨k₀, c k₀⟩) ∧
      b ≠ 0 ∧ ModelGenericPoint.genPt W p / ModelGenericPoint.genPt W ⟨p.1, c p.1⟩ * b = a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SpecialCurvesDim».«exists_ratio_eq_div» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_exists_ratio_eq_div_f96ca149d1d5
