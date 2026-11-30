-- Prove2me | Theorems.hex_e5.hex_42.Thm_GlobalTheory_St_G_InkLoc_hat_glue
-- name    : GlobalTheory.St.G.InkLoc.hat_glue
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:09:55.159693+00:00
-- url     : https://prove2.me/theorems/e542c02a-b01c-5689-bd78-e6e700b33140
-- title:
--   Ink Loc: hat glue
-- statement:
--   The Ink Loc construction uses the hat glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicLatticeFrameConditionCharacterLocal.lean#L180-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicLatticeFrameConditionCharacterLocal.lean#L180-L239

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_9a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlace
import Definitions.hex_d1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeCarryIffForallPlace
import Definitions.hex_8f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeFrameConditionCharacterLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open Formalism.UG.P
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.InkLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.St.G.InkLoc.hat_glue (L : Submodule (𝓞 E) (Fin n → E)) (hL : IsLat L) {k : ℕ} (b : Fin k → Fin n → E ⊗[F] Ad F)
    (T : Set (Fin k)) (g : ℕ) (hg : g ≠ 0) {x : Fin n → E ⊗[F] Ad F} (hx : x ∈ hat F L)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : ∀ w, w ∉ S → (g : 𝓞 F) ∉ w.asIdeal)
    (h : ∀ v ∈ S, InModL (loc v L) g ((fun j => prVec v (b j)) '' T) (prVec v x)) :
    InModL (hat F L) g (b '' T) x := by sorry
