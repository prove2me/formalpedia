-- Prove2me | Theorems.hex_f7.hex_ac.Thm_GlobalTheory_StepTwo_StartInd_chLoc_mem_bkOn
-- name    : GlobalTheory.StepTwo.StartInd.chLoc_mem_bkOn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:59.729822+00:00
-- url     : https://prove2.me/theorems/f7ac0cfe-fb5f-5a0a-9066-8966368797b3
-- title:
--   Start Ind: ch Loc mem bk On
-- statement:
--   The Start Ind construction uses the ch Loc mem bk On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCocycleChangeScalarsBack.lean#L168-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCocycleChangeScalarsBack.lean#L168-L181

import Mathlib
import Definitions.hex_5c.hex_77.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Small2
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_29.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenNormalSubgroupUnderInertia
import Definitions.hex_7a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCocycleChangeScalarsBack
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.StepTwo GlobalTheory.StepTwo.StartInd
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X) (i : X.Tw)
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra (X.O0 i) Λ] [Algebra (X.O0 i) Λ'] (π : Λ →ₐ[X.O0 i] Λ')
  {κ : GE N →* Λˣ} {κ' : GE N →* Λ'ˣ} (hκ : ∀ g, π (κ g : Λˣ) = (κ' g : Λ'ˣ)) {r : ℕ} (ρ : GE N →* GL (Fin r) (X.O0 i))
  {B : Type} [AddCommGroup B] [Module Λ B] [Module Λ' B] (hs : ∀ (a : Λ) (b : B), a • b = π a • b)
variable [TopologicalSpace B] [DiscreteTopology B]

theorem GlobalTheory.StepTwo.StartInd.chLoc_mem_bkOn (hπ : Function.Surjective π) (v : PlE D.host) (hv : v ∈ placesOver D.host.E (X.l i))
    (y : H1 ((repOn ρ κ B).comp (DecV N v).subtype)) :
    chLoc i π hκ ρ hs v y ∈ bkOn bkP i ρ κ' B v ↔ y ∈ bkOn bkP i ρ κ B v := by sorry
