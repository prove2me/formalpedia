-- Prove2me | Theorems.hex_f2.hex_dd.Thm_GlobalTheory_LiftHeisW_exists_ratU_heis
-- name    : GlobalTheory.LiftHeisW.exists_ratU_heis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:33:42.567117+00:00
-- url     : https://prove2.me/theorems/f2ddb6dc-cdbd-5b59-8254-c09f7d6e69fd
-- title:
--   Lift Heis W: exists rat U heis
-- statement:
--   The Lift Heis W construction uses the exists rat U heis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalHeisenbergTranslateExists.lean#L65-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalHeisenbergTranslateExists.lean#L65-L134

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_8e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasisGramEqStatement
import Definitions.hex_e0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetAdaptedBasisStatement
import Definitions.hex_2c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHeisenbergTranslateExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory.LiftHeisW

theorem GlobalTheory.LiftHeisW.exists_ratU_heis : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), (∀ e, σ (σ e) = e) → ∀ (B : Base F E) {m : ℕ} (W : Spc F E (m + 2)) (r s : ℕ), W.IsSkew σ B r s →
    ∀ (W₁ : Spc F E m) (H : Plane E (m + 2) m) (i₀ i₁ : ℕ), H.IsAdapted σ B W W₁ i₀ i₁ → ∀ w₀ : Fin m → E, ∃ γ ∈ ratU σ W.J, ∃ (a : Fin m → AE F E) (α : AE F E),
      crd H γ = Heisenberg₂ a (fun k => inclR (F := F) (AF F) (w₀ k)) α := by sorry
