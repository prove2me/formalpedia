-- Prove2me | Theorems.hex_e5.hex_62.Thm_GlobalTheory_TheRecTransport_exists_of_repRel
-- name    : GlobalTheory.TheRecTransport.exists_of_repRel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:35.289909+00:00
-- url     : https://prove2.me/theorems/e562444d-12d7-5546-b355-e31f77d32908
-- title:
--   The Rec Transport: exists of rep Rel
-- statement:
--   The The Rec Transport construction uses the exists of rep Rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsTheRecOfIsRecLit.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsTheRecOfIsRecLit.lean#L57-L66

import Mathlib
import Definitions.hex_13.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTheRecOfIsRec
import Definitions.hex_18.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReciprocityUniqueOf
import Definitions.hex_10.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransportKeepsCuspidalTwistsCharacters
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceOverTransportRingIsoSymm
import Definitions.hex_4c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceOverTransportRingIsoStatement
import Definitions.hex_52.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsTheRecOfIsRecLit
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.LocLanglands.FieldCompat GlobalTheory.LocLanglands.TransportGL
open GlobalTheory GlobalTheory.TheRecTransport
variable {k k' : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field k'] [ValuativeRel k'] [TopologicalSpace k'] [IsNonarchimedeanLocalField k']

theorem GlobalTheory.TheRecTransport.exists_of_repRel {i : k ≃+* k'} {n : ℕ} (π : IrrRep (GL (Fin n) k)) {x' : IrrGL k'} (H : RepRel i (cls π) x') :
    ∃ (π' : IrrRep (GL (Fin n) k')) (e : π.V ≃ₗ[ℂ] π'.V), x' = cls π' ∧
      ∀ g v, e (π.ρ g v) = π'.ρ (GeneralLinearGroup.map i.toRingHom g) (e v) := by sorry
