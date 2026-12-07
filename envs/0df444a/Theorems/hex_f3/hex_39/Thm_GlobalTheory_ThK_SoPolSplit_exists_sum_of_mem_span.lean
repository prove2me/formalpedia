-- Prove2me | Theorems.hex_f3.hex_39.Thm_GlobalTheory_ThK_SoPolSplit_exists_sum_of_mem_span
-- name    : GlobalTheory.ThK.SoPolSplit.exists_sum_of_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:17:25.370484+00:00
-- url     : https://prove2.me/theorems/f339e666-8f24-5d79-a91f-591733ebaae7
-- title:
--   So Pol Split: exists sum of mem span
-- statement:
--   The So Pol Split construction uses the exists sum of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizedDataTensorDecomposition.lean#L93-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizedDataTensorDecomposition.lean#L93-L103

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ec.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataTensorDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SoPolSplit
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ThK.SoPolSplit.exists_sum_of_mem_span {κ : Type} [Fintype κ] (P : SInf F κ → Prop) (Q : (∀ v : Pl F, (κ → Fv F v) → ℂ) → Prop)
    (hP : ∀ (c : ℂ) f, P f → P (c • f)) (S : Set ((κ → AF F) → ℂ))
    (hS : ∀ Φ ∈ S, ∃ f φ, P f ∧ Q φ ∧ Φ = pure f φ) {Φ : (κ → AF F) → ℂ} (h : Φ ∈ Submodule.span ℂ S) :
    ∃ (m : ℕ) (f : Fin m → SInf F κ) (φ : Fin m → ∀ v : Pl F, (κ → Fv F v) → ℂ),
      (∀ i, P (f i) ∧ Q (φ i)) ∧ Φ = ∑ i, pure (f i) (φ i) := by sorry
