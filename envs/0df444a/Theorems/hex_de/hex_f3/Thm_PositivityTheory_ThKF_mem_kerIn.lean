-- Prove2me | Theorems.hex_de.hex_f3.Thm_PositivityTheory_ThKF_mem_kerIn
-- name    : PositivityTheory.ThKF.mem_kerIn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:34:49.357853+00:00
-- url     : https://prove2.me/theorems/def3ffa6-c4ba-572d-beb5-3aad22e5aa8e
-- title:
--   Th KF: mem ker In
-- statement:
--   The Th KF construction uses the mem ker In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CuspidalClassOfWeilConvergence.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CuspidalClassOfWeilConvergence.lean#L65-L70

import Definitions.hex_a1.hex_8e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsPureML
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_58.hex_d2.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv
import Definitions.hex_16.hex_4f.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CuspidalClassOfWeilConvergence
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
  {B : Base F E} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}

theorem PositivityTheory.ThKF.mem_kerIn {A P : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup P] [Module ℂ P] {S : Submodule ℂ A} {p : A →ₗ[ℂ] P}
    {K : Submodule ℂ A} (hk : ∀ x ∈ S, p x = 0 → x ∈ K) {x : A} (hx : x ∈ S) : p x ∈ kerIn S p K ↔ x ∈ K := by sorry
