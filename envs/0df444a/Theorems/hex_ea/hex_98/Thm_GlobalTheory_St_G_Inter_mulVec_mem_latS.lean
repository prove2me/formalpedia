-- Prove2me | Theorems.hex_ea.hex_98.Thm_GlobalTheory_St_G_Inter_mulVec_mem_latS
-- name    : GlobalTheory.St.G.Inter.mulVec_mem_latS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:22:11.812801+00:00
-- url     : https://prove2.me/theorems/ea9882f1-1bc7-46ef-9655-54af494682e8
-- title:
--   Inter: mul Vec mem lat S
-- statement:
--   The Inter construction uses the mul Vec mem lat S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MulVecMemLatS.lean#L203-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MulVecMemLatS.lean#L203-L219

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_46.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MulVecMemLatS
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
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Inter

theorem GlobalTheory.St.G.Inter.mulVec_mem_latS {F E : Type} [Field F] [CommRing E] [Algebra F E] (R : Type) [CommRing R]
    [Algebra F R] (S : Subring (E ⊗[F] R)) {O : Type} [CommRing O] [Algebra O E] {n k : ℕ}
    (P : Matrix (Fin k) (Fin n) E) (L : Submodule O (Fin n → E)) (M : Submodule O (Fin k → E))
    (h : ∀ x ∈ L, P *ᵥ x ∈ M) (x : Fin n → E ⊗[F] R) (hx : x ∈ latS (F := F) R S L) :
    (P.map (inclE (F := F) R)) *ᵥ x ∈ latS (F := F) R S M := by sorry
