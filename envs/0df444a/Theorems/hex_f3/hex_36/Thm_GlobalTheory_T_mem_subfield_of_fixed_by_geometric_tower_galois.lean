-- Prove2me | Theorems.hex_f3.hex_36.Thm_GlobalTheory_T_mem_subfield_of_fixed_by_geometric_tower_galois
-- name    : GlobalTheory.T.mem_subfield_of_fixed_by_geometric_tower_galois
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:43:32.524332+00:00
-- url     : https://prove2.me/theorems/f336d8c5-39f7-5e71-b65c-f5f4bf6de1f9
-- title:
--   T: mem subfield of fixed by geometric tower galois
-- statement:
--   The T construction uses the mem subfield of fixed by geometric tower galois property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemSubfieldOfFixedByGeometricTowerGaloisStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemSubfieldOfFixedByGeometricTowerGaloisStatement.lean#L10-L11

import Mathlib
import Definitions.hex_5d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSubfieldOfFixedByGeometricTowerGalois
import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapZpInjective
import Definitions.hex_be.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSubfieldOfFixedByGeometricTowerGaloisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.GeoFix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_subfield_of_fixed_by_geometric_tower_galois : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (T : Tower p Ω) (n : ℕ) (F : Subfield Ω), (∀ c : O0 p, algebraMap (O0 p) Ω c ∈ F) → (∀ x : Ω, IsAlgZp p x → x ∈ F) → T.qq n ∈ F → ∀ o : Ω, (∀ g ∈ Ggeo p Ω ⊓ Gn T n, g o = o) → o ∈ F := by sorry
