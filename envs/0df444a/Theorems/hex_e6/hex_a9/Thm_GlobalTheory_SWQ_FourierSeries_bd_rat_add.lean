-- Prove2me | Theorems.hex_e6.hex_a9.Thm_GlobalTheory_SWQ_FourierSeries_bd_rat_add
-- name    : GlobalTheory.SWQ.FourierSeries.bd_rat_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:35:50.572008+00:00
-- url     : https://prove2.me/theorems/e6a99000-a436-5436-ac7b-07b7d48bd6ed
-- title:
--   Fourier Series: bd rat add
-- statement:
--   The Fourier Series construction uses the bd rat add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicFourierSeriesOfSummableCoefficients.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicFourierSeriesOfSummableCoefficients.lean#L14-L17

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_f2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOneStatement
import Definitions.hex_96.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralAdelicVectorsCharacterOrthogonalityStatement
import Definitions.hex_06.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicPeriodicContinuousEqZeroOfFourierCoeffStatement
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicFourierSeriesOfSummableCoefficients
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.FourierSeries
variable {F : Type} [Field F] [NumberField F] {N : ℕ}

theorem GlobalTheory.SWQ.FourierSeries.bd_rat_add (a : Fin N → F) (η ξ : Fin N → F) (u : Fin N → AF F) :
    Bd (AF F) a (rat η + u) (rat ξ) = algebraMap F (AF F) (Bd F a η ξ) + Bd (AF F) a u (rat ξ) := by sorry
