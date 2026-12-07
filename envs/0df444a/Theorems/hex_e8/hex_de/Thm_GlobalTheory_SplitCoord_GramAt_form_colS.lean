-- Prove2me | Theorems.hex_e8.hex_de.Thm_GlobalTheory_SplitCoord_GramAt_form_colS
-- name    : GlobalTheory.SplitCoord.GramAt.form_colS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:37:36.750876+00:00
-- url     : https://prove2.me/theorems/e8de9d0a-b180-5d2d-8612-2941321deb92
-- title:
--   Gram At: form col S
-- statement:
--   The Gram At construction uses the form col S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitBasisGramLocalForm.lean#L54-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitBasisGramLocalForm.lean#L54-L63

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_40.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitBasisGramLocalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.SplitCoord GlobalTheory.SplitCoord.GramAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} (hσ : ∀ x, σ (σ x) = x) {B : Base F E} {n m : ℕ} {W : Spc F E n} {W₁ : Spc F E m}
  {H : Plane E n m} {i₀ i₁ : ℕ} (hH : H.IsAdapted σ B W W₁ i₀ i₁) (hJ : ∀ i j, σ (W.J j i) = -W.J i j)
include hH
include hσ hJ

theorem GlobalTheory.SplitCoord.GramAt.form_colS : ∀ a b : Ix m, form σ W.J (colS H.x H.y H.ι a) (colS H.x H.y H.ι b) = gamS W₁.J a b
  := by sorry
