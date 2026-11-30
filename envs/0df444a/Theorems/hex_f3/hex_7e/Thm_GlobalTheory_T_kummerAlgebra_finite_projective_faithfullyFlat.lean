-- Prove2me | Theorems.hex_f3.hex_7e.Thm_GlobalTheory_T_kummerAlgebra_finite_projective_faithfullyFlat
-- name    : GlobalTheory.T.kummerAlgebra_finite_projective_faithfullyFlat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:43:48.997818+00:00
-- url     : https://prove2.me/theorems/f37e2e06-3676-4764-aeaf-db359117cf52
-- title:
--   T: kummer Algebra finite projective faithfully Flat
-- statement:
--   The T construction uses the kummer Algebra finite projective faithfully Flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraFiniteProjectiveFaithfullyFlatStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraFiniteProjectiveFaithfullyFlatStatement.lean#L7-L8

import Mathlib
import Definitions.hex_39.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraFiniteProjectiveFaithfullyFlat
import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_e2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraFiniteProjectiveFaithfullyFlatStatement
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

theorem GlobalTheory.T.kummerAlgebra_finite_projective_faithfullyFlat : ∀ (B : Type) [CommRing B] (L : Type) [AddCommGroup L] [Module B L] [Module.Invertible B L] (q : ℕ) (φ : MultilinearMap B (fun _ : Fin q => L) B), 0 < q → (∀ p : Ideal B, p.IsPrime → ∃ e : L, φ (fun _ => e) ∉ p) → Module.Finite B (GlobalTheory.KummerAlg.Alg φ) ∧ Module.Projective B (GlobalTheory.KummerAlg.Alg φ) ∧ Module.FaithfullyFlat B (GlobalTheory.KummerAlg.Alg φ) := by sorry
