-- Prove2me | Theorems.hex_fd.hex_d6.Thm_GlobalTheory_AdaptedCover_exists_adapted_of_chart
-- name    : GlobalTheory.AdaptedCover.exists_adapted_of_chart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:24:51.627699+00:00
-- url     : https://prove2.me/theorems/fdd6e090-ca82-5e32-86ec-421aec7b7a12
-- title:
--   Adapted Cover: exists adapted of chart
-- statement:
--   The Adapted Cover construction uses the exists adapted of chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPolydiscExistsAt.lean#L37-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPolydiscExistsAt.lean#L37-L137

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_6b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPolydiscExistsAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.AdaptedCover
noncomputable section

theorem GlobalTheory.AdaptedCover.exists_adapted_of_chart {e m : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (D : Fin m → Set X) (ψ' : OpenPartialHomeomorph X (Fin e → ℂ)) (hψ' : IsCompatChart A ψ')
    (x : X) (hx : x ∈ ψ'.source) (σ' : Fin m → Option (Fin e))
    (hσ' : ∀ k k' i, σ' k = some i → σ' k' = some i → k = k')
    (hD : ∀ k, D k ∩ ψ'.source = {y ∈ ψ'.source | ∃ i, σ' k = some i ∧ ψ' y i = 0}) :
    ∃ (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (σ : Fin m → Option (Fin e)),
      IsAdaptedPolydisc A D ψ σ ∧ x ∈ ψ.source ∧ ψ x = 0 := by sorry
