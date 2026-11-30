-- Prove2me | Theorems.hex_e7.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_forall_mem_chartSecOver_iff_91cc6fcfda4b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_forall_mem_chartSecOver_iff_91cc6fcfda4b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:36:17.146574+00:00
-- url     : https://prove2.me/theorems/e7ff3bdb-09dd-4023-94f0-dc75e1d33a33
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization forall mem chart Sec Over iff 91cc6fcfda4b: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization forall mem cha
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization forall mem chart Sec Over iff 91cc6fcfda4b construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization forall mem chart Sec Over iff 91cc6fcfda4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PBundlePair.lean#L148-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PBundlePair.lean#L148-L180

import Mathlib
import Definitions.hex_21.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisLast
import Definitions.hex_47.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerAlt
import Definitions.hex_6a.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerExtra
import Definitions.hex_72.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PExtension
import Definitions.hex_2c.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PBundlePair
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
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_forall_mem_chartSecOver_iff_91cc6fcfda4b (y : (Σ k, ι k) → Ω) (k₀ : K) {N : ℕ} (e : ι k₀ ≃ Fin (N + 1))
    (δ : K → ℤ) (t : Ω) :
    (∀ I, t ∈ chartSecOver S y k₀ e δ I) ↔ t ∈ secOver S y δ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«forall_mem_chartSecOver_iff» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_forall_mem_chartSecOver_iff_91cc6fcfda4b
