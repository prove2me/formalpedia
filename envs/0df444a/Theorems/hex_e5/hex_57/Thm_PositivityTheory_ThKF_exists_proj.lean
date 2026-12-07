-- Prove2me | Theorems.hex_e5.hex_57.Thm_PositivityTheory_ThKF_exists_proj
-- name    : PositivityTheory.ThKF.exists_proj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:37:13.848322+00:00
-- url     : https://prove2.me/theorems/e5577809-7bd0-5cc8-95da-7a4bdc15fb13
-- title:
--   Th KF: exists proj
-- statement:
--   The Th KF construction uses the exists proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CuspidalClassOfWeilConvergence.lean#L215-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CuspidalClassOfWeilConvergence.lean#L215-L231

import Definitions.hex_a1.hex_8e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsPureML
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_58.hex_d2.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv
import Definitions.hex_16.hex_4f.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CuspidalClassOfWeilConvergence
import Theorems.hex_b3.hex_28.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_exists_proj
import Theorems.hex_9c.hex_fc.Thm_GlobalTheory_ColPeriodCompare_exists_proj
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

theorem PositivityTheory.ThKF.exists_proj (hp : IsPair B M χX χW om r s r' s') :
    ∃ (π : Module.End ℂ ((Fin n × Fin d → Fv F B.v₁) → ℂ)) (O : Module.End ℂ (Fn F n d)),
      (∀ x, π x ∈ Submodule.span ℂ (M.SoLoc B.ψ B.τ₁)) ∧ (∀ Φ ∈ M.So B.ψ B.τ₁, O Φ = Φ) ∧
      ∀ (f : SInf F _) φ, (∀ᶠ v in cofinite, φ v = M.vac v) → O (pure f φ) = pure f (Function.update φ B.v₁ (π (φ B.v₁))) := by sorry
