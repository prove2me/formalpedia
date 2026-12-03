-- Prove2me | Theorems.hex_f7.hex_c5.Thm_P2M_Formalism_BasicNotions_Examples__exampleIdeal_principal_factor_a0bca26cdcef
-- name    : P2M_Formalism_BasicNotions_Examples__exampleIdeal_principal_factor_a0bca26cdcef
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:00:25.177428+00:00
-- url     : https://prove2.me/theorems/f7c519aa-ea07-5773-8792-c8f9cad1dca2
-- title:
--   P2 M Formalism Basic Notions Examples  example Ideal principal factor a0bca26cdcef: P2 M Formalism Basic Notions Examples  example Ideal principal factor a0bca26cdcef
-- statement:
--   The P2 M Formalism Basic Notions Examples  example Ideal principal factor a0bca26cdcef construction uses the P2 M Formalism Basic Notions Examples  example Ideal principal factor a0bca26cdcef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleLayerExistsGenerators.lean#L181-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleLayerExistsGenerators.lean#L181-L186

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_84.hex_11.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Primes
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Theorems.hex_df.hex_81.Thm_Formalism_BasicNotions_hypOdd_of_hostHyp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
open scoped Pointwise
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂

theorem P2M_Formalism_BasicNotions_Examples__exampleIdeal_principal_factor_a0bca26cdcef : ∃ 𝔟 : Ideal (𝓞 (hostE ζ0 a0 b0)),
    differentIdeal (𝓞 (KinE ζ0 a0 b0)) (𝓞 (hostE ζ0 a0 b0)) =
      𝔟 * (conjE (hypOdd_of_hostHyp hostHyp0) layer0 • 𝔟) ∧
    𝔟 ⊔ conjE (hypOdd_of_hostHyp hostHyp0) layer0 • 𝔟 = ⊤ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«exampleIdeal_principal_factor» := P2M_Formalism_BasicNotions_Examples__exampleIdeal_principal_factor_a0bca26cdcef
