-- Prove2me | Theorems.hex_dd.hex_a9.Thm_GlobalTheory_T_cuspidal_generalized_space_span_closed
-- name    : GlobalTheory.T.cuspidal_generalized_space_span_closed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:05:01.742996+00:00
-- url     : https://prove2.me/theorems/dda918ab-f69b-539d-9c6c-574f3b7d7b9e
-- title:
--   T: cuspidal generalized space span closed
-- statement:
--   The T construction uses the cuspidal generalized space span closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalGeneralizedSpaceSpanClosedStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalGeneralizedSpaceSpanClosedStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalGeneralizedSpaceSpanClosed
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_0c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalGeneralizedSpaceSpanClosedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cuspidal_generalized_space_span_closed : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (L : Subgroup (GL (Fin a) (Af E))) (W : Type) [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Kinf E a) W) (J : Set (Module.End ℂ (Sm E a))), ∀ φ ∈ Submodule.span ℂ {φ : Sm E a | φ ∈ genSpace L ρ J ∧ IsCuspidal φ.1}, φ ∈ genSpace L ρ J ∧ IsCuspidal φ.1 := by sorry
