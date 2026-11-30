-- Prove2me | Theorems.hex_e1.hex_65.Thm_GlobalTheory_T_exists_injective_cochainModel_trivialProjectiveBundle
-- name    : GlobalTheory.T.exists_injective_cochainModel_trivialProjectiveBundle
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T00:13:53.798724+00:00
-- url     : https://prove2.me/theorems/e165b45d-2817-5265-b211-b1f6bf60dba5
-- title:
--   T: exists injective cochain Model trivial Projective Bundle
-- statement:
--   The T construction uses the exists injective cochain Model trivial Projective Bundle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInjectiveCochainModelTrivialProjectiveBundStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInjectiveCochainModelTrivialProjectiveBundStatement.lean#L8-L9

import Mathlib
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveCochainModelTrivialProjectiveBund
import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_3a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveCochainModelTrivialProjectiveBundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_injective_cochainModel_trivialProjectiveBundle : ∀ (q : ℕ) [NeZero q] (N : ℕ) (i : ℤ), ∃ (J : Cx (ZMod q)) (ψ : ∀ j : Fin N, Cocycle (res (ZMod q) (tw q (i - (j : ℕ)))) J (2 * (j : ℕ))), J.IsStrictlyGE 0 ∧ (∀ n, CategoryTheory.Injective (J.X n)) ∧ ∀ F : PSh, Inv q (disc.obj F) → ∀ n : ℤ, ∃ e : CohomologyClass ((chains (ZMod q)).obj (disc.obj F)) J n ≃+ Ht q (pullback (trivV N (disc.obj F)) (PGL.pr N)) n i, ∀ a : ∀ j : Fin N, Ht q (disc.obj F) (n - 2 * (j : ℕ)) (i - (j : ℕ)), e (∑ j, cpost _ (ψ j) (n - 2 * (j : ℕ)) n (by omega) (a j)) = pbfMap q (trivV N (disc.obj F)) n i a := by sorry
