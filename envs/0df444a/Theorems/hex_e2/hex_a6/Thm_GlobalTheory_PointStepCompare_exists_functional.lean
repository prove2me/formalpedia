-- Prove2me | Theorems.hex_e2.hex_a6.Thm_GlobalTheory_PointStepCompare_exists_functional
-- name    : GlobalTheory.PointStepCompare.exists_functional
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:17:40.409608+00:00
-- url     : https://prove2.me/theorems/e2a6cd52-ce9d-5262-96f5-105ea0d0ed4b
-- title:
--   Point Step Compare: exists functional
-- statement:
--   The Point Step Compare construction uses the exists functional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsPosHermOfPositive.lean#L224-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsPosHermOfPositive.lean#L224-L249

import Mathlib
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_1f.hex_27.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPointStatement
import Definitions.hex_a8.hex_3c.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_SpansOverField
import Definitions.hex_58.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedHermitianSpace
import Definitions.hex_90.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesInhabited
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumPosOfTensorPos
import Definitions.hex_89.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsPosHermOfPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PointStepCompare
open NumberField IsLocalRing ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.IndefiniteRowSideFullHecke.PairingFromOuterAgreement
open GlobalTheory.IndefiniteRowSideFullHecke.BalancedHermitianSpace (Bil leastExponent IsIntegralFn IsPositiveFn IsBalancedSpace evalSum)
variable (E : Type) [Field E] [NumberField E]
variable {X : Type} [AddCommGroup X] [Module (𝓞 E) X]
variable [IsCMField E]
variable {S : Submodule ℝ (Bil X)}
variable [Module.Free ℤ X] [Module.Finite ℤ X]

theorem GlobalTheory.PointStepCompare.exists_functional (hS : IsBalancedSpace E S) {w : 𝓞 E} (hw : w + bar E w = 1) {n : ℕ}
    {x x' : Fin n → X} (hl : IsPosHerm E (outer E x x')) :
    ∃ l : S →ₗ[ℝ] ℝ, IsIntegralFn S l ∧ IsPositiveFn S l ∧
      ∀ β : S, l β = pairing (fun a c => (β : Bil X) a c) x x' := by sorry
