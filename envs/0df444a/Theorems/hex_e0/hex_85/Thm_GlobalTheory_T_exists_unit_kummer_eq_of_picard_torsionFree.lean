-- Prove2me | Theorems.hex_e0.hex_85.Thm_GlobalTheory_T_exists_unit_kummer_eq_of_picard_torsionFree
-- name    : GlobalTheory.T.exists_unit_kummer_eq_of_picard_torsionFree
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:22:13.010654+00:00
-- url     : https://prove2.me/theorems/e0853f21-ba4e-5872-9e7f-48a9c78f4b56
-- title:
--   T: exists unit kummer eq of picard torsion Free
-- statement:
--   The T construction uses the exists unit kummer eq of picard torsion Free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitKummerEqOfPicardTorsionFreeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitKummerEqOfPicardTorsionFreeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_82.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitKummerEqOfPicardTorsionFree
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitKummerEqOfPicardTorsionFreeStatement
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

theorem GlobalTheory.T.exists_unit_kummer_eq_of_picard_torsionFree : ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A], IsUnit (q : A) → (∀ c : CommRing.Pic A, c ^ q = 1 → c = 1) → ∀ x : Ht q (sp A) 1 1, ∃ u : (Γ(Spec (CommRingCat.of A), ⊤))ˣ, kum q u = x := by sorry
