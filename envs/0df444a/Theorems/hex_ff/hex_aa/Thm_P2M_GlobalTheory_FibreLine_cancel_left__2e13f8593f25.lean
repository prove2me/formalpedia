-- Prove2me | Theorems.hex_ff.hex_aa.Thm_P2M_GlobalTheory_FibreLine_cancel_left__2e13f8593f25
-- name    : P2M_GlobalTheory_FibreLine_cancel_left__2e13f8593f25
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:48:10.11849+00:00
-- url     : https://prove2.me/theorems/ffaab4aa-e3f5-5083-be8a-2de41f6ac70d
-- title:
--   P2 M Global Theory Fibre Line cancel left  2e13f8593f25: P2 M Global Theory Fibre Line cancel left  2e13f8593f25
-- statement:
--   The P2 M Global Theory Fibre Line cancel left  2e13f8593f25 construction uses the P2 M Global Theory Fibre Line cancel left  2e13f8593f25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixFibreProductStableLatticeChainLine.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixFibreProductStableLatticeChainLine.lean#L18-L24

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_02.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixFibreProductStableLatticeChainLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
open Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FibreLine

theorem P2M_GlobalTheory_FibreLine_cancel_left__2e13f8593f25 {O : Type} [CommRing O] {a a' b c : ℕ} {A : Matrix (Fin a) (Fin b) O}
    {A' : Matrix (Fin a') (Fin b) O} (hA : ∀ v, A *ᵥ v = 0 → A' *ᵥ v = 0 → v = 0)
    {X Y : Matrix (Fin b) (Fin c) O} (h : A * X = A * Y) (h' : A' * X = A' * Y) : X = Y := by sorry

alias «GlobalTheory».«FibreLine».«cancel_left₂» := P2M_GlobalTheory_FibreLine_cancel_left__2e13f8593f25
