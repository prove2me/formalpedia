-- Prove2me | Theorems.hex_ef.hex_76.Thm_PositivityTheory_ThKF0_pair_tw
-- name    : PositivityTheory.ThKF0.pair_tw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:26:19.170429+00:00
-- url     : https://prove2.me/theorems/ef767343-7631-5268-b513-6fadf9f8c42d
-- title:
--   Th KF0: pair tw
-- statement:
--   The Th KF0 construction uses the pair tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvalZeroMemAdelicSchwartzAdmittedForms.lean#L153-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvalZeroMemAdelicSchwartzAdmittedForms.lean#L153-L179

import Definitions.hex_b2.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EqZeroOfTheta
import Definitions.hex_28.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOriginStatement
import Definitions.hex_2f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantFormStatement
import Definitions.hex_47.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryDoubledBlockDiagOneStatement
import Definitions.hex_d1.hex_88.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvalZeroMemAdelicSchwartzAdmittedForms
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKF0
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.ThKF0.pair_tw (hT : TwEx) (hC : SiegelChar) (σ : E →ₐ[F] E) (hσ : IsCMExt F E σ) {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
    (M M₁ : Model σ X W) {ψ : AddChar (AF F) ℂ} {χX χW : Chr F E} (hψ : IsStd ψ) (hX : ∀ i j, σ (X.J j i) = X.J i j)
    (hXd : X.J.det ≠ 0) (hW : ∀ i j, σ (W.J j i) = -W.J i j) (hWd : W.J.det ≠ 0) (hr : RatRel M.co M₁.co) (hr' : RatRel M₁.co M.co)
    {om om₁ : Rep σ X W} (h : M.IsWeil ψ χX χW om) (h₁ : M₁.IsWeil ψ χX χW om₁) {e} (he : Tw ψ M.co M₁.co e) :
    ∀ x, ∀ Φ ∈ schA F (Fin n × Fin d), e (om x Φ) = om₁ x (e Φ) := by sorry
