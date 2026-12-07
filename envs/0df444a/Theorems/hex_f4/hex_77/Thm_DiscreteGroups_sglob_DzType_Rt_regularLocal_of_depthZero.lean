-- Prove2me | Theorems.hex_f4.hex_77.Thm_DiscreteGroups_sglob_DzType_Rt_regularLocal_of_depthZero
-- name    : DiscreteGroups.sglob.DzType.Rt.regularLocal_of_depthZero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:53:55.65218+00:00
-- url     : https://prove2.me/theorems/f477271e-4707-52c8-a764-d7b9282ddf58
-- title:
--   Rt: regular Local of depth Zero
-- statement:
--   The Rt construction uses the regular Local of depth Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RegularLocalOfDepthZero.lean#L129-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RegularLocalOfDepthZero.lean#L129-L130

import Mathlib
import Definitions.hex_b4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RegularLocalOfDepthZero
import Definitions.hex_b4.hex_3e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzBigDef
import Definitions.hex_25.hex_76.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRankBound
import Definitions.hex_a3.hex_70.Def_Development_DiscreteGroups_GlobalIrreducibility_RegularLocalOfDepthZero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Rt
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin GlobalTheory.PendOf
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem DiscreteGroups.sglob.DzType.Rt.regularLocal_of_depthZero : GlobalTheory.NRows.Hypotheses₂ → DiscreteGroups.sglob.DzType.DepthZeroInertiaBig → ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (Γ : GrpSide D), GreenLab Γ → RegLoc hL D := by sorry
