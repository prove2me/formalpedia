-- Prove2me | Theorems.hex_fe.hex_f9.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_tie_FF
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.tie_FF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:22:35.486571+00:00
-- url     : https://prove2.me/theorems/fef99504-ea64-5493-994c-83e4df651c58
-- title:
--   Normal Form Relations: tie FF
-- statement:
--   The Normal Form Relations construction uses the tie FF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/EvQTrJBFF.lean#L51-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/EvQTrJBFF.lean#L51-L83

import Definitions.hex_71.hex_80.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_StepCpt
import Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc
import Definitions.hex_8e.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibMain
import Definitions.hex_ad.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomEmpty
import Definitions.hex_51.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocOpAdj
import Definitions.hex_51.hex_0a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CellSmoothness
import Definitions.hex_69.hex_34.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_EvQTrJBFF
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.MainStatements.NFTie
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.tie_FF (hLL : LocLift) (p : KB.Pl P Wp Wq) {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)} (he : IsFrameB P p.T.base e)
    (hG : GaugeQQ P p.T.base e) {Lm : R.LevelData (MA.A P (MA.DQ P)) P.r} (hM : MA.IsModelLevel P (MA.DQ P) Lm)
    {w : List C.Letter} (hw : KB.CutWord P p.l0 w) (a : Wd.Ix (Fin w.length))
    (hloc : Loc (gM P p.l0 Lm (D.positionted w) a)) {Dop : B.DiffOp P.k P.r Wp Wq}
    (hS : B.SmoothCoef (B.GPos p.T.base) Dop) (hC : B.Commutes p.T.base (B.GPos p.T.base) Dop)
    (hΘ : ∀ F, ∀ g ∈ C6.domL p.T.base ∅, p.Θ.Θ w a F g = B.opApply Dop F g)
    {J H : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} (hJ : J ∈ FFKB p)
    (hH : ∀ g ∈ JF.Om P.k P.r p.T.base.z p.T.base.z', B.opApply Dop J g = B.JF p.T.base H g)
    (q : MA.Qp P.r P.TT) (h0 : B.JF p.T.base H (B.gq p.T.base q.1) ≠ 0) (ρ : M.Ty P) :
    rawJ P p.T.base e (B.JF p.T.base H) ρ q =
      MA.evQ P (MA.actA P (gM P p.l0 Lm (D.positionted w) a) (trJB P p.T.base e J) ρ) q := by sorry
