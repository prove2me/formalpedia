-- Prove2me | Theorems.hex_f7.hex_6a.Thm_GlobalTheory_T_not_square_linear_factor_of_pencilLineDiscriminant_ne_zero
-- name    : GlobalTheory.T.not_square_linear_factor_of_pencilLineDiscriminant_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T18:59:19.046184+00:00
-- url     : https://prove2.me/theorems/f76a7a3a-96d2-5efd-9310-08765fdfdac0
-- title:
--   T: not square linear factor of pencil Line Discriminant ne zero
-- statement:
--   The T construction uses the not square linear factor of pencil Line Discriminant ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotSquareLinearFactorOfPencilLineDiscriminantNeZStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotSquareLinearFactorOfPencilLineDiscriminantNeZStatement.lean#L10-L11

import Mathlib
import Definitions.hex_62.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotSquareLinearFactorOfPencilLineDiscriminantNeZ
import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
import Definitions.hex_18.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapLine
import Definitions.hex_c7.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotSquareLinearFactorOfPencilLineDiscriminantNeZStatement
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

theorem GlobalTheory.T.not_square_linear_factor_of_pencilLineDiscriminant_ne_zero : ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (D N δ : ℕ) (f : MvPolynomial (Fin (D + 1) × Fin N) F) (s : Fin D → Fin N → K) (a b : Fin N → K), 1 ≤ δ → (GlobalTheory.PencilDisc.line s a b f).natDegree ≤ δ → (GlobalTheory.PencilDisc.line s a b f).coeff δ = MvPolynomial.aeval (GlobalTheory.HSChoice.join s b) f → GlobalTheory.PencilDisc.disc δ s a b f ≠ 0 → GlobalTheory.HSChoice.NoSquare (GlobalTheory.HSChoice.spec s f) := by sorry
