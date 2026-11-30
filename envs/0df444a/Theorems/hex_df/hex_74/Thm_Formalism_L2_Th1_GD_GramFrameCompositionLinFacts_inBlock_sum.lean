-- Prove2me | Theorems.hex_df.hex_74.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_inBlock_sum
-- name    : Formalism.L2.Th1.GD.GramFrameCompositionLinFacts.inBlock_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:03:55.343135+00:00
-- url     : https://prove2.me/theorems/df740e62-84fd-5697-9506-dfae12d1a277
-- title:
--   Gram Frame Composition Lin Facts: in Block sum
-- statement:
--   The Gram Frame Composition Lin Facts construction uses the in Block sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/GramFrameCompositionMvExpFact.lean#L111-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/GramFrameCompositionMvExpFact.lean#L111-L128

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

theorem Formalism.L2.Th1.GD.GramFrameCompositionLinFacts.inBlock_sum {ι B α : Type} (k : B) (s : Finset α) (f : α → MvPowerSeries ι K) :
    inBlock k (∑ a ∈ s, f a) = ∑ a ∈ s, inBlock k (f a) := by sorry
