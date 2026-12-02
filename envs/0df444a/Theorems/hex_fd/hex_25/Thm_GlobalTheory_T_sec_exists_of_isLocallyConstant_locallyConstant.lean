-- Prove2me | Theorems.hex_fd.hex_25.Thm_GlobalTheory_T_sec_exists_of_isLocallyConstant_locallyConstant
-- name    : GlobalTheory.T.sec_exists_of_isLocallyConstant_locallyConstant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T15:28:47.188211+00:00
-- url     : https://prove2.me/theorems/fd250424-eef3-5150-b3da-27138dc44d33
-- title:
--   T: sec exists of is Locally Constant locally Constant
-- statement:
--   The T construction uses the sec exists of is Locally Constant locally Constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecLocallyConstantStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecLocallyConstantStatement.lean#L9-L10

import Mathlib
import Definitions.hex_5e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecLocallyConstant
import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantApply
import Definitions.hex_27.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecLocallyConstantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sec_exists_of_isLocallyConstant_locallyConstant : ∀ (R : Type) [CommRing R] (F : Shv R), Finitary F → ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (B : Type) [CommRing B], (∀ t : Sec F (Spec (CommRingCat.of (LocallyConstant X B))), IsLocallyConstant (fun x : X => Sec.res (Spec.map (CommRingCat.ofHom (LocallyConstant.evalRingHom x))) t)) ∧ Function.Injective (fun (t : Sec F (Spec (CommRingCat.of (LocallyConstant X B)))) (x : X) => Sec.res (Spec.map (CommRingCat.ofHom (LocallyConstant.evalRingHom x))) t) ∧ ∀ ψ : X → Sec F (Spec (CommRingCat.of B)), IsLocallyConstant ψ → ∃ t : Sec F (Spec (CommRingCat.of (LocallyConstant X B))), ∀ x, Sec.res (Spec.map (CommRingCat.ofHom (LocallyConstant.evalRingHom x))) t = ψ x := by sorry
