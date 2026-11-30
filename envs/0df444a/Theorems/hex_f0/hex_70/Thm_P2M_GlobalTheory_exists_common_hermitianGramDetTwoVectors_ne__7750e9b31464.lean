-- Prove2me | Theorems.hex_f0.hex_70.Thm_P2M_GlobalTheory_exists_common_hermitianGramDetTwoVectors_ne__7750e9b31464
-- name    : P2M_GlobalTheory_exists_common_hermitianGramDetTwoVectors_ne__7750e9b31464
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:14:43.053615+00:00
-- url     : https://prove2.me/theorems/f070af6b-5703-5f1e-aeb1-802b6860d0a1
-- title:
--   P2 M Global Theory exists common hermitian Gram Det Two Vectors ne  7750e9b31464: P2 M Global Theory exists common hermitian Gram Det Two Vectors ne  7750e9b31464
-- statement:
--   The P2 M Global Theory exists common hermitian Gram Det Two Vectors ne  7750e9b31464 construction uses the P2 M Global Theory exists common hermitian Gram Det Two Vectors ne  7750e9b31464 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonHermitianGramDetTwoVectorsNe.lean#L101-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonHermitianGramDetTwoVectorsNe.lean#L101-L129

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_e6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNormOne
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_3b.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonHermitianGramDetTwoVectorsNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.PlaneNorm
open scoped TensorProduct
noncomputable section
open GlobalTheory.GramVec

theorem P2M_GlobalTheory_exists_common_hermitianGramDetTwoVectors_ne__7750e9b31464 : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), 2 ≤ M → IsHermND σ J → ∀ x y : Fin M → E, hE σ J x x ≠ 0 → hE σ J y y ≠ 0 → ∃ w : Fin M → E, gram2E σ J x w ≠ 0 ∧ gram2E σ J w y ≠ 0 := by sorry

alias «GlobalTheory».«exists_common_hermitianGramDetTwoVectors_ne'» := P2M_GlobalTheory_exists_common_hermitianGramDetTwoVectors_ne__7750e9b31464
