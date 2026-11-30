-- Prove2me | Theorems.hex_e1.hex_e6.Thm_P2M_GlobalTheory_T_projective_tensor_of_fibre_projective__49e28f4d3f37
-- name    : P2M_GlobalTheory_T_projective_tensor_of_fibre_projective__49e28f4d3f37
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:02:51.247167+00:00
-- url     : https://prove2.me/theorems/e1e68028-ba03-5e9f-89f6-4281fab70098
-- title:
--   P2 M Global Theory T projective tensor of fibre projective  49e28f4d3f37: P2 M Global Theory T projective tensor of fibre projective  49e28f4d3f37
-- statement:
--   The P2 M Global Theory T projective tensor of fibre projective  49e28f4d3f37 construction uses the P2 M Global Theory T projective tensor of fibre projective  49e28f4d3f37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveTensorOfFibreProjectiveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveTensorOfFibreProjectiveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_07.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveTensorOfFibreProjective
import Mathlib
import Definitions.hex_16.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorModOfTmul
import Definitions.hex_e2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveTensorOfFibreProjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_projective_tensor_of_fibre_projective__49e28f4d3f37 : ∀ (C k B : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] [Field k] [CommRing B] (σ : C →+* k), Function.Surjective σ → ∀ (H V : Type 1) [AddCommGroup H] [Module C H] [AddCommGroup V] [Module k V] (ρ : B →+* Module.End C H) (ρ' : B →+* Module.End k V) (f : H →ₛₗ[σ] V), Module.Finite C H → Module.Projective C H → Function.Surjective f → (∀ h, f h = 0 → h ∈ RingHom.ker σ • (⊤ : Submodule C H)) → (∀ x h, f (ρ x h) = ρ' x (f h)) → (letI := GlobalTheory.HTSummand.tensorModOf ρ'; Module.Projective (k ⊗[ℤ] B) V) → letI := GlobalTheory.HTSummand.tensorModOf ρ; Module.Projective (C ⊗[ℤ] B) H := by sorry

alias «GlobalTheory».«T».«projective_tensor_of_fibre_projective'» := P2M_GlobalTheory_T_projective_tensor_of_fibre_projective__49e28f4d3f37
