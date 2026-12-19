-- Prove2me | Theorems.hex_fe.hex_dc.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_gxMulti_all
-- name    : UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.gxMulti_all
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T05:58:29.180323+00:00
-- url     : https://prove2.me/theorems/fedca110-c8a0-5fdd-8044-4ac0c26803ff
-- title:
--   Imaginary Quadratic Eta Character: gx Multi all
-- statement:
--   The Imaginary Quadratic Eta Character construction uses the gx Multi all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/LeviBlockInduction/GxMulti.lean#L365-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/LeviBlockInduction/GxMulti.lean#L365-L368

import Definitions.hex_d2.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_LeviBlockInduction_GxDefs
import Definitions.hex_03.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_LeviBlockInduction_GxMulti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Parabolic
open GroundTheory.Automorphic.GodementJacquet
open scoped NNReal ENNReal Classical ValuativeRel
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
set_option linter.unusedSectionVars false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  [∀ n : ℕ, MeasurableSpace (GL (Fin n) F)] [∀ n : ℕ, BorelSpace (GL (Fin n) F)]
  {W : Type} [AddCommGroup W] [Module ℂ W]

theorem UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.gxMulti_all (hB : GxBlock) {ψ : AddChar F Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) :
    ∀ r, GxMulti F W ψ r
  := by sorry
