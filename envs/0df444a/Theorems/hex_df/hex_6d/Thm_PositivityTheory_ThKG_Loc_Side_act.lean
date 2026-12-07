-- Prove2me | Theorems.hex_df.hex_6d.Thm_PositivityTheory_ThKG_Loc_Side_act
-- name    : PositivityTheory.ThKG.Loc.Side.act
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:27:51.76+00:00
-- url     : https://prove2.me/theorems/df6d4b30-58c0-52a5-8d73-9a4be6999817
-- title:
--   Side: act
-- statement:
--   The Side construction uses the act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ISmulEqZero.lean#L87-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ISmulEqZero.lean#L87-L91

import Definitions.hex_19.hex_62.Def_Development_WeilBound_ThetaLifts_LocalTheory_UatClosure
import Definitions.hex_f2.hex_23.Def_Development_WeilBound_ThetaLifts_LocalTheory_ISmulEqZero
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
variable {B : Base F E} {M : Model σ X W} {om : Rep σ X W} {P : Type} [AddCommGroup P] [Module ℂ P] {Q : Pl F → Type}
  [∀ v, AddCommGroup (Q v)] [∀ v, Module ℂ (Q v)] {pi : SInf F (Fin n × Fin d) →ₗ[ℂ] P} {p : ∀ v, Fl F v n d →ₗ[ℂ] Q v}
  {S : ∀ v : Pl F, Submodule ℂ (Fl F v n d)}

theorem PositivityTheory.ThKG.Loc.Side.act (s : Side B M om pi p S) {φ} (h : admitted M S φ) (f : SInf F _) {v x y} (hx : x ∈ S v) {T}
    (a : Acts (evFin F v) T x y) : T (pure f (Function.update φ v x)) = pure f (Function.update φ v y) := by sorry
