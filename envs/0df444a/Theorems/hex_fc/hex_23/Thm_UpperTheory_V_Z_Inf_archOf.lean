-- Prove2me | Theorems.hex_fc.hex_23.Thm_UpperTheory_V_Z_Inf_archOf
-- name    : UpperTheory.V.Z.Inf.archOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T01:19:58.446489+00:00
-- url     : https://prove2.me/theorems/fc2357e1-5dbe-5fc9-aaef-ec9ceb19e70b
-- title:
--   Inf: arch Of
-- statement:
--   The Inf construction uses the arch Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ArchimedeanSchwartz/ArchimedeanDerivatives/ArchOf.lean#L13-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ArchimedeanSchwartz/ArchimedeanDerivatives/ArchOf.lean#L13-L54

import Definitions.hex_99.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_HodgeTateFromSandwich
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Definitions.hex_4d.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ArchimedeanDerivatives_ArchOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Polynomial Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.HenQ UpperTheory.V.Z.Bc
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.GJStandardL GroundTheory.Automorphic.GodementJacquet
open GroundTheory.Automorphic.GLnLocal
open scoped SchwartzMap Classical
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL

theorem UpperTheory.V.Z.Inf.archOf :
    UpperTheory.V.Z.Inf.ArchOf := by sorry
