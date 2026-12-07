-- Prove2me | Theorems.hex_e1.hex_20.Thm_GlobalTheory_WFamilyBar_acts_mul
-- name    : GlobalTheory.WFamilyBar.acts_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:13:11.106209+00:00
-- url     : https://prove2.me/theorems/e1201bbb-4211-5290-b188-c082581d4fb6
-- title:
--   WFamily Bar: acts mul
-- statement:
--   The WFamily Bar construction uses the acts mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearBarIntertwinerExists.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearBarIntertwinerExists.lean#L16-L24

import Mathlib
import Definitions.hex_8d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalTranslationEquivariant
import Definitions.hex_19.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarFunctionalGoodPlace
import Definitions.hex_e2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryDeterminedBySplitImage
import Definitions.hex_be.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarIntertwinerExists
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ed.hex_1b.Thm_GlobalTheory_ThK_LocalOps_acts_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.WFamilyBar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}

theorem GlobalTheory.WFamilyBar.acts_mul (hT : IsTriple B G X om om') {v : Pl F} {h₁ h₂ : UA σ G.W.J}
    {φ φ₂ φ₃ : (Fin a' × Fin (a + a') → Fv F v) → ℂ}
    (h2 : Acts (evFin F v) (om' (1, h₂)) φ φ₂) (h1 : Acts (evFin F v) (om' (1, h₁)) φ₂ φ₃) :
    Acts (evFin F v) (om' (1, h₁ * h₂)) φ φ₃ := by sorry
