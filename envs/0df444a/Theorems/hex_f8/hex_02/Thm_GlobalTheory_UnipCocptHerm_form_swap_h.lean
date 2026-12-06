-- Prove2me | Theorems.hex_f8.hex_02.Thm_GlobalTheory_UnipCocptHerm_form_swap_h
-- name    : GlobalTheory.UnipCocptHerm.form_swap_h
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:22:56.04888+00:00
-- url     : https://prove2.me/theorems/f80284c0-a51c-5e96-bc70-4d839b402278
-- title:
--   Unip Cocpt Herm: form swap h
-- statement:
--   The Unip Cocpt Herm construction uses the form swap h property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianPlaneUnipotentIdentity.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianPlaneUnipotentIdentity.lean#L14-L19

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementDet
import Definitions.hex_00.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianPlaneUnipotentIdentity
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
noncomputable section
open GlobalTheory GlobalTheory.UnipCocptHerm
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.UnipCocptForm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnipCocptHerm.form_swap_h (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (hherm : ∀ i j, σ (J j i) = J i j)
    (hσ : ∀ x, σ (σ x) = x) (a b : Fin n → E) : form σ J a b = σ (form σ J b a) := by sorry
