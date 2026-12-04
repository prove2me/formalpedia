-- Prove2me | Theorems.hex_ee.hex_4a.Thm_GlobalTheory_AVGood_fixed_ne_bot_of_mem_support
-- name    : GlobalTheory.AVGood.fixed_ne_bot_of_mem_support
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:46:57.30221+00:00
-- url     : https://prove2.me/theorems/ee4a9f92-7507-516e-9790-a8b20c740d16
-- title:
--   AVGood: fixed ne bot of mem support
-- statement:
--   The AVGood construction uses the fixed ne bot of mem support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FixedNeBotOfMemSupport.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FixedNeBotOfMemSupport.lean#L23-L30

import Mathlib
import Definitions.hex_42.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RecTExists
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_30.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContractNeZero
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_9f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToralAndGoodOfIsSpherical
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
import Definitions.hex_a2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedNeBotOfMemSupport
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain
open ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.RecT GlobalTheory.HeightCounting
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.AVGood
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.AVGood.fixed_ne_bot_of_mem_support {x : IrrGL k} (hx : fixed x.rep (KOne k (Fin x.1)) ≠ ⊥)
    {s : Multiset (IrrGL k)} (hs : HasSupport x.rep s) {y : IrrGL k} (hy : y ∈ s) :
    fixed y.rep (KOne k (Fin y.1)) ≠ ⊥ := by sorry
