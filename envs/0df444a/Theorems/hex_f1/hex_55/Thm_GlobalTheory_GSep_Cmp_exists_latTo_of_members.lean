-- Prove2me | Theorems.hex_f1.hex_55.Thm_GlobalTheory_GSep_Cmp_exists_latTo_of_members
-- name    : GlobalTheory.GSep.Cmp.exists_latTo_of_members
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T03:14:25.83904+00:00
-- url     : https://prove2.me/theorems/f155ac40-34e0-5495-bfdc-81216f986c0f
-- title:
--   Cmp: exists lat To of members
-- statement:
--   The Cmp construction uses the exists lat To of members property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLabelPreservingLatticeIsoOfMembers.lean#L138-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLabelPreservingLatticeIsoOfMembers.lean#L138-L140

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_e7.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDVRLocalEmbeddingNormal
import Definitions.hex_1f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLabelsSurjectiveHomLatticeModLevelStatement
import Definitions.hex_b9.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibrePointsJoinedBySpecialisationChainStatement
import Definitions.hex_a0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaMemberThroughModelPointStatement
import Definitions.hex_90.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitLiftToSemiAbelianModelStatement
import Definitions.hex_79.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianExtendingModelAboveThetaSystemStatement
import Definitions.hex_59.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMembersLatticesIsoOfSpecializesDvrStatement
import Definitions.hex_39.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedMemberBaseChangeInjectiveLocalHomStatement
import Definitions.hex_4b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabelPreservingLatticeIsoOfMembers
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.Cmp
open GlobalTheory.GSep GlobalTheory.GSep.GMem
variable {I : Type} {X₁ : GSet} {z₁ : X₁.M.Z} {act : I → (X₁.ρ.P.A ⟶ X₁.ρ.P.A)}

theorem GlobalTheory.GSep.Cmp.exists_latTo_of_members : ∀ (I : Type) (X₁ : GlobalTheory.GSep.GSet) (z₁ : X₁.M.Z) (act : I → (X₁.ρ.P.A ⟶ X₁.ρ.P.A)), GlobalTheory.GSep.IsAct X₁ act → ∀ (V₀ : Type) [CommRing V₀] [IsDomain V₀] [IsLocalRing V₀] (ev₀ : X₁.M.Z.presheaf.stalk z₁ →+* V₀) (X₀ : Type) [AddCommGroup X₀] (t₀ : X₀ → V₀) (δ₀ : I → X₀ → X₀) (𝔪₀ : GlobalTheory.GSep.GMem X₁ z₁ act V₀ ev₀ X₀ t₀ δ₀) (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V] (ev : X₁.M.Z.presheaf.stalk z₁ →+* V) (X : Type) [AddCommGroup X] (t : X → V) (δ : I → X → X) (𝔪 : GlobalTheory.GSep.GMem X₁ z₁ act V ev X t δ), 𝔪₀.LatTo 𝔪 := by sorry
