-- Prove2me | Theorems.hex_e4.hex_48.Thm_GlobalTheory_ExpFrame_exists_levelAction
-- name    : GlobalTheory.ExpFrame.exists_levelAction
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T08:44:45.768853+00:00
-- url     : https://prove2.me/theorems/e448043f-4b82-5262-b6ff-3a10a20474ba
-- title:
--   Exp Frame: exists level Action
-- statement:
--   The Exp Frame construction uses the exists level Action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LiftFrameEmbeddingBase.lean#L106-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LiftFrameEmbeddingBase.lean#L106-L144

import Mathlib
import Definitions.hex_36.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SumExpSt
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_27.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLevFnPow
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_47.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LiftFrameEmbeddingBase
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_97.hex_de.Thm_GlobalTheory_IsLogBounded_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.ExpFrame
open Formalism.CohomologicalDescent.DepthNonnegative

theorem GlobalTheory.ExpFrame.exists_levelAction {l : ℕ} [Fact l.Prime] {J : Type} [Group J] {ι : Type} [Fintype ι] {n : ℕ} {A : Type} [CommRing A] (S : Subring A)
    (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (ev : ι → (A →+* PadicAlgCl l)) (h2 : ∀ τ z, ev τ z ∈ K)
    (h3 : ∀ τ, ∀ z ∈ S, ‖ev τ z‖ ≤ 1) (y : J →* GL (Fin n) S) (χ : J →* ℂˣ) {M : ℕ} (hM : 0 < M) (hχ : ∀ κ, χ κ ^ M = 1)
    (hK : ∀ z : PadicAlgCl l, z ^ M = 1 → z ∈ K) (io : PadicAlgCl l ≃+* ℂ) (sh : ι → ℤ) :
    ∃ (kap : J →* (ι → GL (Fin n) (integralClosure ℤ_[l] K))) (chi : J →* (integralClosure ℤ_[l] K)ˣ),
      (∀ κ τ a b, GlobalTheory.AdeleEv.embInt K ((kap κ τ).val a b) = ev τ ((y κ).val a b)) ∧
      ∀ κ, io (GlobalTheory.AdeleEv.embInt K (chi κ) * ∏ τ, GlobalTheory.AdeleEv.embInt K (kap κ τ).val.det ^ sh τ) * ((χ κ : ℂˣ) : ℂ) = 1 := by sorry
