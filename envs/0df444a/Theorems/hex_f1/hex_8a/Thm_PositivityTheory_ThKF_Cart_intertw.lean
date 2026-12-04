-- Prove2me | Theorems.hex_f1.hex_8a.Thm_PositivityTheory_ThKF_Cart_intertw
-- name    : PositivityTheory.ThKF.Cart.intertw
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:02:02.158486+00:00
-- url     : https://prove2.me/theorems/f18af3b0-9f97-5970-86d6-556a2d65b64d
-- title:
--   Cart: intertw
-- statement:
--   The Cart construction uses the intertw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/Cartan.lean#L60-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/Cartan.lean#L60-L74

import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_c8.hex_45.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanA
import Definitions.hex_17.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_EvIHalfTrace
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_db.hex_9a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Cartan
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
open GlobalTheory.RealLift
open PositivityTheory.ThKF.Cart
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
variable {X : Spc F E n} {W : Spc F E d} {B : Base F E} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}

theorem PositivityTheory.ThKF.Cart.intertw (hp : IsPair B M χX χW om r s r' s')
    (D : Matrix (Fin n) (Fin d) (AE F E) → (SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n × Fin d)))
    (hD : ∀ u, At (evI F) u → ∀ f, SD (fun t => M.co.rho B.ψ (realAd F t • u)) f (D u f)) {x T} (hT : IsArchOp om x T)
    (u) (hu : At (evI F) u) (f) : T (D u f) = D (mat x.1 * u * (mat x.2)ᵀ) (T f) := by sorry
