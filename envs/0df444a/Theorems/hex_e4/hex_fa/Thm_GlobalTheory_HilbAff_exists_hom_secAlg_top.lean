-- Prove2me | Theorems.hex_e4.hex_fa.Thm_GlobalTheory_HilbAff_exists_hom_secAlg_top
-- name    : GlobalTheory.HilbAff.exists_hom_secAlg_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:59:10.734283+00:00
-- url     : https://prove2.me/theorems/e4fa36b4-aa09-48ff-97b8-fe081d874222
-- title:
--   Hilb Aff: exists hom sec Alg top
-- statement:
--   The Hilb Aff construction uses the exists hom sec Alg top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomAffineHilbertBaseSectionRingHom.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomAffineHilbertBaseSectionRingHom.lean#L15-L19

import Mathlib
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSecAlgTop
import Definitions.hex_cb.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomAffineHilbertBaseSectionRingHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
open GlobalTheory GlobalTheory.HilbAff

theorem GlobalTheory.HilbAff.exists_hom_secAlg_top (Z : Scheme.{0}) (C : Type) [CommRing C] (Φ : C →+* Γ(Z, ⊤)) :
    ∃ h : Z ⟶ Spec (CommRingCat.of C), GlobalTheory.HilbAff.secAlg C h ⊤ = Φ := by sorry
