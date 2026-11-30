-- Prove2me | Theorems.hex_e4.hex_2f.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_pair_row
-- name    : Formalism.L2.Th1.GD.GramFrameCompositionLinFacts.pair_row
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:03:23.075808+00:00
-- url     : https://prove2.me/theorems/e42ff87c-e4dc-54e6-8843-88c86680732f
-- title:
--   Gram Frame Composition Lin Facts: pair row
-- statement:
--   The Gram Frame Composition Lin Facts construction uses the pair row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/GramFrameCompositionMvExpFact.lean#L178-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/GramFrameCompositionMvExpFact.lean#L178-L197

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.C
open Formalism.L2.Th1.G
open Formalism.L2.Th1.G.PairedSquareConstantCoefficients
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.GD.GramFrameCompositionLinFacts
variable {K : Type} [Field K]

theorem Formalism.L2.Th1.GD.GramFrameCompositionLinFacts.pair_row {H : Type} [Fintype H] [DecidableEq H] {N0 N1 : ℕ} (u : H → K)
    (x : Fin 4 × ((Bool × H) × Fin N0 × Fin N1)) :
    (∑ y : Fin 4 × ((Bool × H) × Fin N0 × Fin N1), MvPowerSeries.C
        (if x.1 = y.1 ∧ x.2.1.2 = y.2.1.2 ∧ x.2.2 = y.2.2 ∧ x.2.1.1 ≠ y.2.1.1 then u x.2.1.2 else 0) *
        MvPowerSeries.X x * MvPowerSeries.X y :
      MvPowerSeries (Fin 4 × ((Bool × H) × Fin N0 × Fin N1)) K) =
      MvPowerSeries.C (u x.2.1.2) * MvPowerSeries.X x *
        MvPowerSeries.X (x.1, ((!x.2.1.1, x.2.1.2), x.2.2)) := by sorry
