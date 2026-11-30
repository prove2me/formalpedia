-- Prove2me | Theorems.hex_f7.hex_5e.Thm_GlobalTheory_T_finiteIntegers_topology
-- name    : GlobalTheory.T.finiteIntegers_topology
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:36:51.200607+00:00
-- url     : https://prove2.me/theorems/f75ec09d-53e5-5d5c-a661-c7107ee64dfe
-- title:
--   T: finite Integers topology
-- statement:
--   The T construction uses the finite Integers topology property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteIntegersTopologyStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteIntegersTopologyStatement.lean#L9-L10

import Mathlib
import Definitions.hex_34.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteIntegersTopology
import Mathlib
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_f0.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteIntegersTopologyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.ModuLR
open scoped NNReal ENNReal TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finiteIntegers_topology : ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))), CompactSpace (OPart F S) ∧ SecondCountableTopology (OPart F S) ∧ T2Space (OPart F S) := by sorry
