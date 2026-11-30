-- Prove2me | Theorems.hex_f1.hex_e2.Thm_GlobalTheory_ThetaSupPair_inner_coordEq
-- name    : GlobalTheory.ThetaSupPair.inner_coordEq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:02:35.738684+00:00
-- url     : https://prove2.me/theorems/f1e28a16-7b6c-59b2-8a66-3ebbad6e30d7
-- title:
--   Theta Sup Pair: inner coord Eq
-- statement:
--   The Theta Sup Pair construction uses the inner coord Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SupLeEuclidean.lean#L215-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SupLeEuclidean.lean#L215-L227

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_5e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsLinearIndependentNormLeSuccMin
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralLeOfDisjointTranslates
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizes
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_a0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SupLeEuclidean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaSupPair
open MeasureTheory

theorem GlobalTheory.ThetaSupPair.inner_coordEq (D : D7) (T : Tor D) (N N' : ℕ) (ha : 0 < area T.abelian₂)
    (hc : (((Real.sqrt (area T.abelian₂))⁻¹ : ℝ) : ℂ) ≠ 0) (x y : VC D N N') :
    inner ℂ (coordEq D N N' _ hc y) (coordEq D N N' _ hc x) = Hf D T x y := by sorry
