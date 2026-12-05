-- Prove2me | Theorems.hex_f1.hex_96.Thm_PositivityTheory_Pf1_CLGD_Bridge_normal_subgroupOf
-- name    : PositivityTheory.Pf1.CLGD.Bridge.normal_subgroupOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T22:54:08.919582+00:00
-- url     : https://prove2.me/theorems/f1967fb9-c878-51f5-bfc5-9179e6447b44
-- title:
--   Bridge: normal subgroup Of
-- statement:
--   The Bridge construction uses the normal subgroup Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/Bridge.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/Bridge.lean#L27-L32

import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_f5.hex_75.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Topology commutatorElement
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.Bridge
variable {G : Type*} [Group G]

theorem PositivityTheory.Pf1.CLGD.Bridge.normal_subgroupOf {U W V : Subgroup G} (hUW : U ≤ W) (hWV : W ≤ V) (hc : ⁅V, V⁆ ≤ U) :
    (U.subgroupOf W).Normal := by sorry
