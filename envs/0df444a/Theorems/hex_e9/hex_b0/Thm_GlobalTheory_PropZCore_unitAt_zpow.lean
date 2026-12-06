-- Prove2me | Theorems.hex_e9.hex_b0.Thm_GlobalTheory_PropZCore_unitAt_zpow
-- name    : GlobalTheory.PropZCore.unitAt_zpow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:45:16.429121+00:00
-- url     : https://prove2.me/theorems/e9b0c085-6b9e-5ea7-8464-a63595227b8c
-- title:
--   Prop ZCore: unit At zpow
-- statement:
--   The Prop ZCore construction uses the unit At zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularSectionExtendsOverFibre.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularSectionExtendsOverFibre.lean#L16-L25

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_a7.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReducedFibrePointStatement
import Definitions.hex_16.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalSectionUnitStalkStatement
import Definitions.hex_11.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularSectionExtendsOverFibre
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.PropZCore

theorem GlobalTheory.PropZCore.unitAt_zpow {X : Scheme.{0}} [IsIntegral X] {x : X} {g : X.functionField} (h : UnitAt x g)
    (n : ℤ) : UnitAt x (g ^ n) := by sorry
