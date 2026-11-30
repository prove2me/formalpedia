-- Prove2me | Theorems.hex_f1.hex_40.Thm_P2M_GlobalTheory_T_free_of_principal_maximalIdeal_of_ker_smul_le__f0680bd2f907
-- name    : P2M_GlobalTheory_T_free_of_principal_maximalIdeal_of_ker_smul_le__f0680bd2f907
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:33:00.576556+00:00
-- url     : https://prove2.me/theorems/f140dc74-2721-5dc4-a876-fa332f42e2db
-- title:
--   P2 M Global Theory T free of principal maximal Ideal of ker smul le  f0680bd2f907: P2 M Global Theory T free of principal maximal Ideal of ker smul le  f0680bd2f907
-- statement:
--   The P2 M Global Theory T free of principal maximal Ideal of ker smul le  f0680bd2f907 construction uses the P2 M Global Theory T free of principal maximal Ideal of ker smul le  f0680bd2f907 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeOfPrincipalMaximalIdealOfKerSmulLeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeOfPrincipalMaximalIdealOfKerSmulLeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_bc.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfPrincipalMaximalIdealOfKerSmulLe
import Mathlib
import Definitions.hex_46.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfPrincipalMaximalIdealOfKerSmulLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_free_of_principal_maximalIdeal_of_ker_smul_le__f0680bd2f907 : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (x : R), IsLocalRing.maximalIdeal R = Ideal.span {x} → ∀ (N : Type 1) [AddCommGroup N] [Module R N], Module.Finite R N → (∀ n : N, x • n = 0 → n ∈ Ideal.span {a : R | x * a = 0} • (⊤ : Submodule R N)) → Module.Free R N := by sorry

alias «GlobalTheory».«T».«free_of_principal_maximalIdeal_of_ker_smul_le'» := P2M_GlobalTheory_T_free_of_principal_maximalIdeal_of_ker_smul_le__f0680bd2f907
