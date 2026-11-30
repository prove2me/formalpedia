-- Prove2me | Theorems.hex_f1.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelTwistGenerated_twist_sub_eq_chartSecOver_a4423d242947
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelTwistGenerated_twist_sub_eq_chartSecOver_a4423d242947
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:32:03.017676+00:00
-- url     : https://prove2.me/theorems/f1b586aa-505f-526e-830f-710779cadcb7
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Twist Generated twist sub eq chart Sec Over a4423d242947: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localiz
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Twist Generated twist sub eq chart Sec Over a4423d242947 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Twist Generated twist sub eq chart Sec Over a4423d242947 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSubEqChartSecOver.lean#L75-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSubEqChartSecOver.lean#L75-L122

import Mathlib
import Definitions.hex_dd.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraMore
import Definitions.hex_2c.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PBundlePair
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_d5.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSubEqChartSecOver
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ModelTwistGenerated
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {K : Type} [Fintype K] {ι : K → Type}
variable [DecidableEq K]
variable {N : ℕ} {y : (Σ k, ι k) → Ω} {k₀ : K} (e : ι k₀ ≃ Fin (N + 1))
local notation "X" => IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelTwistGenerated_twist_sub_eq_chartSecOver_a4423d242947 (β : K → ℤ)
    (Q : Kleiman.LineBundle S (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm))
    (hQ : ∀ c : ℤ, (Q.twist (Kleiman.twistSys S (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) c)).secs =
      secOver S y (β + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀))
    (c : ℕ) (I : Kleiman.Chart (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)) :
    ((Q.twist (Kleiman.twistSys S (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) (c : ℤ))).sub I : Set Ω) =
      chartSecOver S y k₀ e (β + (c : ℤ) • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ModelTwistGenerated».«twist_sub_eq_chartSecOver» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelTwistGenerated_twist_sub_eq_chartSecOver_a4423d242947
