-- Prove2me | Theorems.hex_fc.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_HT_FinrankDualChartSequence_finrank_dual_eq_of_projective
-- name    : GlobalTheory.CompanionTheory.Ar.HT.FinrankDualChartSequence.finrank_dual_eq_of_projective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:54:29.473793+00:00
-- url     : https://prove2.me/theorems/fc65d8ec-04df-581a-808a-dd3391dc140f
-- title:
--   Finrank Dual Chart Sequence: finrank dual eq of projective
-- statement:
--   The Finrank Dual Chart Sequence construction uses the finrank dual eq of projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ChartSequenceHolds.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ChartSequenceHolds.lean#L17-L24

import Mathlib
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_92.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartDualPairingStatement
import Definitions.hex_50.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartTestPointStatement
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartNonUnitPStatement
import Definitions.hex_15.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartDifferentBoundStatement
import Definitions.hex_c9.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartDivisibilityStatement
import Definitions.hex_16.hex_75.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectiveSplitModuloElementStatement
import Definitions.hex_9b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankDualAndRangeDualMapBaseChange
import Definitions.hex_d9.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartSequenceHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.FinrankDualChartSequence

theorem GlobalTheory.CompanionTheory.Ar.HT.FinrankDualChartSequence.finrank_dual_eq_of_projective (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.Projective A M] : finrank A (Module.Dual A M) = finrank A M := by sorry
