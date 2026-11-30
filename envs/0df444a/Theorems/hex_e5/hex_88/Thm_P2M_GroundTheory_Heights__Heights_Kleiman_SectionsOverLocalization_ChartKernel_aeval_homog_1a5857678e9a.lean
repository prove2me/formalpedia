-- Prove2me | Theorems.hex_e5.hex_88.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_aeval_homog_1a5857678e9a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_aeval_homog_1a5857678e9a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:31:45.703343+00:00
-- url     : https://prove2.me/theorems/e588372c-27ab-5115-97a1-3723cf35bb78
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Chart Kernel aeval homog 1a5857678e9a: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Chart Kernel aeval
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Chart Kernel aeval homog 1a5857678e9a construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Chart Kernel aeval homog 1a5857678e9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/BlockDegLeTotalDegree.lean#L60-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/BlockDegLeTotalDegree.lean#L60-L77

import Mathlib
import Definitions.hex_97.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerFurther
import Definitions.hex_5a.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_BlockDegLeTotalDegree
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ChartKernel
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type}
variable {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_aeval_homog_1a5857678e9a (w : (Σ k, ι k) → Ω) {c : ∀ k, ι k} (hw : ∀ k, w ⟨k, c k⟩ ≠ 0) {D : ℕ}
    {g : MvPolynomial (Σ k, ι k) S} (hD : ∀ e ∈ g.support, ∀ k, blockDeg e k ≤ D) :
    aeval w (homog c D g) = (∏ k, w ⟨k, c k⟩ ^ D) * aeval (fun p => w p / w ⟨p.1, c p.1⟩) g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ChartKernel».«aeval_homog» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_aeval_homog_1a5857678e9a
