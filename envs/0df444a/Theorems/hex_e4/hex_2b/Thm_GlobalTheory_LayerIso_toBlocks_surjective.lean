-- Prove2me | Theorems.hex_e4.hex_2b.Thm_GlobalTheory_LayerIso_toBlocks_surjective
-- name    : GlobalTheory.LayerIso.toBlocks_surjective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:29:02.148275+00:00
-- url     : https://prove2.me/theorems/e42b7bac-8e28-5332-bb98-0eb014b36a47
-- title:
--   Layer Iso: to Blocks surjective
-- statement:
--   The Layer Iso construction uses the to Blocks surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnitaryLayerCoordsToBlocks.lean#L141-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnitaryLayerCoordsToBlocks.lean#L141-L161

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_6b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryLayerCoordsToBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.LayerIso
variable {n m d : ℕ} {W : ℕ → Submodule ℂ (Fin n → ℂ)} {r : ℕ → ℕ}
  {U : ∀ b, Matrix (Fin n) (Fin (r b)) ℂ} {B : Fin d → Matrix (Fin n) (Fin n) ℂ} {deg : Fin d → ℕ}

theorem GlobalTheory.LayerIso.toBlocks_surjective (hU : Biorth r m U (fun b => (U b)ᴴ))
    (hW : ∀ k y, y ∈ W k ↔ ∀ b, k ≤ b → (U b)ᴴ *ᵥ y = 0)
    (hB : ∀ i k, (B i * (B k)ᴴ).trace = if i = k then 1 else 0)
    (hL : ∀ c, lowers W c = Submodule.span ℂ (B '' {i | c ≤ deg i})) (c : ℕ) :
    Function.Surjective (toBlocks m U B deg c) := by sorry
