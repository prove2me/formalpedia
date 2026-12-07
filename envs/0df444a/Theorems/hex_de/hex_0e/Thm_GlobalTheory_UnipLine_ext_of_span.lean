-- Prove2me | Theorems.hex_de.hex_0e.Thm_GlobalTheory_UnipLine_ext_of_span
-- name    : GlobalTheory.UnipLine.ext_of_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:18:17.303539+00:00
-- url     : https://prove2.me/theorems/de0ed9a5-7bf7-5941-9d53-80dbc41292d4
-- title:
--   Unip Line: ext of span
-- statement:
--   The Unip Line construction uses the ext of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFixingVectorPreserves.lean#L54-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFixingVectorPreserves.lean#L54-L63

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingVectorPreserves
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.UnipLine.ext_of_span {n n₁ : ℕ} {x y : Fin n → AE F E} {ι : Matrix (Fin n) (Fin n₁) (AE F E)}
    (hs : ∀ w, ∃ (a b : AE F E) (z : Fin n₁ → AE F E), w = a • x + ι *ᵥ z + b • y)
    {P Q : Matrix (Fin n) (Fin n) (AE F E)} (hx : P *ᵥ x = Q *ᵥ x) (hy : P *ᵥ y = Q *ᵥ y)
    (hi : ∀ z, P *ᵥ (ι *ᵥ z) = Q *ᵥ (ι *ᵥ z)) : P = Q := by sorry
