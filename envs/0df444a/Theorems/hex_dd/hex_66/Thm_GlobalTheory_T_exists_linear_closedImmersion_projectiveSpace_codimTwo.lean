-- Prove2me | Theorems.hex_dd.hex_66.Thm_GlobalTheory_T_exists_linear_closedImmersion_projectiveSpace_codimTwo
-- name    : GlobalTheory.T.exists_linear_closedImmersion_projectiveSpace_codimTwo
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:48:54.833905+00:00
-- url     : https://prove2.me/theorems/dd668859-8d29-505f-8637-5525a79dc63a
-- title:
--   T: exists linear closed Immersion projective Space codim Two
-- statement:
--   The T construction uses the exists linear closed Immersion projective Space codim Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearClosedImmersionProjectiveSpaceCodimTStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearClosedImmersionProjectiveSpaceCodimTStatement.lean#L8-L9

import Mathlib
import Definitions.hex_f7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearClosedImmersionProjectiveSpaceCodimT
import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_da.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearClosedImmersionProjectiveSpaceCodimTStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_linear_closedImmersion_projectiveSpace_codimTwo : ∀ (F : Type) [Field F] (N : ℕ), ∃ ℓ : PSpace F N ⟶ PSpace F (N + 2), IsClosedImmersion ℓ ∧ ℓ ≫ PSpace.str F (N + 2) = PSpace.str F N ∧ ∀ y, 2 ≤ ringKrullDim ((PSpace F (N + 2)).presheaf.stalk (ℓ y)) := by sorry
