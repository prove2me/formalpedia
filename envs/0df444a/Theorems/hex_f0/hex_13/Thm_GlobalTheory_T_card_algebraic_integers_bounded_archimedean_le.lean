-- Prove2me | Theorems.hex_f0.hex_13.Thm_GlobalTheory_T_card_algebraic_integers_bounded_archimedean_le
-- name    : GlobalTheory.T.card_algebraic_integers_bounded_archimedean_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:42:26.925951+00:00
-- url     : https://prove2.me/theorems/f013de24-a603-59be-8a54-1c7d5af2a4e1
-- title:
--   T: card algebraic integers bounded archimedean le
-- statement:
--   The T construction uses the card algebraic integers bounded archimedean le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardAlgebraicIntegersBoundedArchimedeanLeStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardAlgebraicIntegersBoundedArchimedeanLeStatement.lean#L9-L10

import Mathlib
import Definitions.hex_c3.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardAlgebraicIntegersBoundedArchimedeanLe
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_10.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousIntegralInvMulOfLocallyIntegrable
import Definitions.hex_0b.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardAlgebraicIntegersBoundedArchimedeanLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspQuot GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_algebraic_integers_bounded_archimedean_le : ∀ (E : Type) [Field E] [NumberField E], ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → {ξ : 𝓞 E | ∀ w : InfinitePlace E, w (ξ : E) ≤ T}.Finite ∧ ({ξ : 𝓞 E | ∀ w : InfinitePlace E, w (ξ : E) ≤ T}.ncard : ℝ) ≤ C * T ^ m := by sorry
