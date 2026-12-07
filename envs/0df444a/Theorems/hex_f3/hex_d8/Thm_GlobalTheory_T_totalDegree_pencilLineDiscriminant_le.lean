-- Prove2me | Theorems.hex_f3.hex_d8.Thm_GlobalTheory_T_totalDegree_pencilLineDiscriminant_le
-- name    : GlobalTheory.T.totalDegree_pencilLineDiscriminant_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T18:58:48.333868+00:00
-- url     : https://prove2.me/theorems/f3d87a7b-4c6c-5241-a309-62a0bd11464f
-- title:
--   T: total Degree pencil Line Discriminant le
-- statement:
--   The T construction uses the total Degree pencil Line Discriminant le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalDegreePencilLineDiscriminantLeStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalDegreePencilLineDiscriminantLeStatement.lean#L10-L11

import Mathlib
import Definitions.hex_c3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreePencilLineDiscriminantLe
import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
import Definitions.hex_18.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapLine
import Definitions.hex_f2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreePencilLineDiscriminantLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory.HSChoice GlobalTheory.PencilDisc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.totalDegree_pencilLineDiscriminant_le : ∀ (F : Type) [Field F] (D N δ : ℕ) (f : MvPolynomial (Fin (D + 1) × Fin N) F), IsMultiHomogeneous (fun _ => δ) f → ∀ ξ₀ ξ₁ : Fin N → F, (GlobalTheory.PencilDisc.disc δ (fun i j => (MvPolynomial.X (i, j) : MvPolynomial (Fin D × Fin N) F)) (fun j => MvPolynomial.C (ξ₀ j)) (fun j => MvPolynomial.C (ξ₁ j)) f).totalDegree ≤ 2 * D * δ ^ 2 := by sorry
