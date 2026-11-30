-- Prove2me | Theorems.hex_ff.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_term_single_4159c6c535dd
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_term_single_4159c6c535dd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:26:56.779506+00:00
-- url     : https://prove2.me/theorems/ffdd7ca5-04ce-59ec-bfb2-dfa8a208a9c7
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish term single 4159c6c535dd: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Van
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish term single 4159c6c535dd construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish term single 4159c6c535dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechConstVanish.lean#L74-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechConstVanish.lean#L74-L85

import Mathlib
import Definitions.hex_2a.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ConstVanishHypSegment
import Definitions.hex_98.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechConstVanish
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell faceSign)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
  {V : Type} [AddCommGroup V]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_term_single_4159c6c535dd {n : ℕ} (f : Cell K ι n → V) (I : ∀ k, Finset (ι k)) (k : K) (i : ι k)
    (hI : I k = {i})
    [Decidable ((∀ l, (Function.update I k ((I k).erase i) l).Nonempty) ∧
        ∑ l, ((Function.update I k ((I k).erase i) l).card - 1) = n)] :
    (if h : (∀ l, (Function.update I k ((I k).erase i) l).Nonempty) ∧
        ∑ l, ((Function.update I k ((I k).erase i) l).card - 1) = n then
      faceSign I k i • f ⟨Function.update I k ((I k).erase i), h⟩ else 0) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CechConstVanish».«term_single» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_term_single_4159c6c535dd
