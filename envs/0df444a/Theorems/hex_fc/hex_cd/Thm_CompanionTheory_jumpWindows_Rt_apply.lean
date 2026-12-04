-- Prove2me | Theorems.hex_fc.hex_cd.Thm_CompanionTheory_jumpWindows_Rt_apply
-- name    : CompanionTheory.jumpWindows.Rt_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:09:37.073058+00:00
-- url     : https://prove2.me/theorems/fccd589e-c787-58ac-891c-459255a5bb68
-- title:
--   jump Windows: Rt apply
-- statement:
--   The jump Windows construction uses the Rt apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SegmentRepresentations/RapidDecayFamilies/WhittakerVanishingImpliesZero.lean#L31-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SegmentRepresentations/RapidDecayFamilies/WhittakerVanishingImpliesZero.lean#L31-L31

import Definitions.hex_68.hex_8f.Def_CompanionTheory_AutomorphicTheory_SegmentRepresentations_RapidDecayFamilies_MirabolicColumnBlock
import Definitions.hex_a5.hex_80.Def_P2M_Def_CompanionTheory_AutomorphicTheory_SegmentRepresentations_JacquetShalikaBounds_lift_levelP_alt__1bfd2b3b745bef4e
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_b8.hex_d9.Def_CompanionTheory_AutomorphicTheory_SegmentRepresentations_RapidDecayFamilies_WhittakerVanishingImpliesZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open CompanionTheory CompanionTheory.jumpWindows
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem CompanionTheory.jumpWindows.Rt_apply (h g : GA E a) (φ : XB E a) : Rt E a h φ g = φ (g * h) := by sorry

attribute [defeq] CompanionTheory.jumpWindows.Rt_apply
