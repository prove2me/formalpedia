-- Prove2me | Theorems.hex_e3.hex_8f.Thm_P2M_GlobalTheory_T_isAdicComplete_span_natCast_of_finite_projective__533dd7ec65e6
-- name    : P2M_GlobalTheory_T_isAdicComplete_span_natCast_of_finite_projective__533dd7ec65e6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:50:23.065109+00:00
-- url     : https://prove2.me/theorems/e38f18c2-cb65-557b-bcd8-7d3ea8c8f93c
-- title:
--   P2 M Global Theory T is Adic Complete span nat Cast of finite projective  533dd7ec65e6: P2 M Global Theory T is Adic Complete span nat Cast of finite projective  533dd7ec65e6
-- statement:
--   The P2 M Global Theory T is Adic Complete span nat Cast of finite projective  533dd7ec65e6 construction uses the P2 M Global Theory T is Adic Complete span nat Cast of finite projective  533dd7ec65e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAdicCompleteSpanNatCastStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAdicCompleteSpanNatCastStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f8.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteSpanNatCast
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNaturaStatement
import Definitions.hex_c1.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteSpanNatCastStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isAdicComplete_span_natCast_of_finite_projective__533dd7ec65e6 : ∀ (p : ℕ) (O A : Type) [CommRing O] [CommRing A] [Algebra O A] [Module.Finite O A] [Module.Projective O A] [IsAdicComplete (Ideal.span {(p : O)}) O], IsAdicComplete (Ideal.span {(p : A)}) A := by sorry

alias «GlobalTheory».«T».«isAdicComplete_span_natCast_of_finite_projective'» := P2M_GlobalTheory_T_isAdicComplete_span_natCast_of_finite_projective__533dd7ec65e6
