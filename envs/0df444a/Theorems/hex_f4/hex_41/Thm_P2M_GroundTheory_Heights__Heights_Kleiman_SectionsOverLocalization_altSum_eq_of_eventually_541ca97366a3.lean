-- Prove2me | Theorems.hex_f4.hex_41.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_altSum_eq_of_eventually_541ca97366a3
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_altSum_eq_of_eventually_541ca97366a3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:34:57.163272+00:00
-- url     : https://prove2.me/theorems/f44135f9-d9e7-5af0-b933-d23a6fd10705
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization alt Sum eq of eventually 541ca97366a3: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization alt Sum eq of event
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization alt Sum eq of eventually 541ca97366a3 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization alt Sum eq of eventually 541ca97366a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AltSumEqOfEventually.lean#L29-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AltSumEqOfEventually.lean#L29-L56

import Mathlib
import Definitions.hex_49.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraLast
import Definitions.hex_65.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastMore
import Definitions.hex_1d.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideExtra
import Definitions.hex_03.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreAlt
import Definitions.hex_d1.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeMIdealOverGraph
import Definitions.hex_85.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrLenPrimeOfEqFinrank
import Definitions.hex_f9.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AltSumEqOfEventually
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
open MvPolynomial Filter
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver mIdealOver)
noncomputable section
variable {K : Type}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_altSum_eq_of_eventually_541ca97366a3 (p : MvPolynomial K ℚ) {n : ℕ} (δ : Fin n → K → ℤ) (D : ℚ)
    (h : ∀ᶠ m : K → ℤ in atTop,
      ∑ T : Finset (Fin n), (-1 : ℚ) ^ T.card * eval (fun k => (((m - ∑ i ∈ T, δ i) k : ℤ) : ℚ)) p = D)
    (z : K → ℤ) :
    ∑ T : Finset (Fin n), (-1 : ℚ) ^ T.card * eval (fun k => (((z - ∑ i ∈ T, δ i) k : ℤ) : ℚ)) p = D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«altSum_eq_of_eventually» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_altSum_eq_of_eventually_541ca97366a3
