-- Prove2me | Theorems.hex_ff.hex_75.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_hyps_9a31b5291a54
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_hyps_9a31b5291a54
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:23:33.805235+00:00
-- url     : https://prove2.me/theorems/ff75f355-5865-5e33-a1d5-d0d61e3d6c46
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract hyps 9a31b5291a54: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract hyps 9a31b5
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract hyps 9a31b5291a54 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract hyps 9a31b5291a54 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellPosExact.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellPosExact.lean#L29-L38

import Mathlib
import Definitions.hex_f7.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellHOfCellSec
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_hyps_9a31b5291a54 :
    (∀ k, (fun _ : (Σ _ : Unit, Fin 2) => (1 : ℚ)) ⟨k, (fun _ => (0 : Fin 2) : ∀ _ : Unit, Fin 2) k⟩ ≠ 0) ∧
    (∀ I : ∀ _ : Unit, Finset (Fin 2), (∀ k, (I k).Nonempty) →
      ¬ CellMeets (fun _ : (Σ _ : Unit, Fin 2) => (1 : ℚ)) I → (⊤ : Submodule ℚ ℚ) = ⊥) ∧
    (∀ I I' : ∀ _ : Unit, Finset (Fin 2), (∀ k, (I k).Nonempty) → (∀ k, I k ⊆ I' k) →
      CellMeets (fun _ : (Σ _ : Unit, Fin 2) => (1 : ℚ)) I' → (⊤ : Submodule ℚ ℚ) ≤ ⊤) ∧
    (∀ I : ∀ _ : Unit, Finset (Fin 2), (∀ k, (I k).Nonempty) → ∀ _ : Unit,
      (⊤ : Submodule ℚ ℚ) = ⊤) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«hyps» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_hyps_9a31b5291a54
