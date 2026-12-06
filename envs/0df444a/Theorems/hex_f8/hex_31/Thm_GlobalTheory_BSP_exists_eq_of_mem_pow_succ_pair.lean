-- Prove2me | Theorems.hex_f8.hex_31.Thm_GlobalTheory_BSP_exists_eq_of_mem_pow_succ_pair
-- name    : GlobalTheory.BSP.exists_eq_of_mem_pow_succ_pair
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T23:27:16.914358+00:00
-- url     : https://prove2.me/theorems/f83142a5-4711-5d78-9179-c088e98c8fe6
-- title:
--   BSP: exists eq of mem pow succ pair
-- statement:
--   The BSP construction uses the exists eq of mem pow succ pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RegularAndBoundedTorsionOfAdicTopologicalBasis.lean#L41-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RegularAndBoundedTorsionOfAdicTopologicalBasis.lean#L41-L50

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_83.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Imports
import Definitions.hex_5c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RegularAndBoundedTorsionOfAdicTopologicalBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BSP
variable {A Q : Type} [CommRing A] [CommRing Q] {i : A →+* Q} {J : Ideal A} {ι : Type}

theorem GlobalTheory.BSP.exists_eq_of_mem_pow_succ_pair (a d : A) (n : ℕ) {x : A}
    (hx : x ∈ (Ideal.span {a} ⊔ Ideal.span {d}) ^ (n + 1)) :
    ∃ u : A, ∃ w ∈ (Ideal.span {a} ⊔ Ideal.span {d}) ^ n, x = a ^ (n + 1) * u + d * w := by sorry
