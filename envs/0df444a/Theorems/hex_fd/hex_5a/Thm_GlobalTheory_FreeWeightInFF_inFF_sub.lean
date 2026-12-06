-- Prove2me | Theorems.hex_fd.hex_5a.Thm_GlobalTheory_FreeWeightInFF_inFF_sub
-- name    : GlobalTheory.FreeWeightInFF.inFF_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:54:43.185565+00:00
-- url     : https://prove2.me/theorems/fd5a45c2-3422-5893-9345-75afe38ef7ab
-- title:
--   Free Weight In FF: in FF sub
-- statement:
--   The Free Weight In FF construction uses the in FF sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SquareIntegrableSingularMetricOrderOne.lean#L189-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SquareIntegrableSingularMetricOrderOne.lean#L189-L321

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_05.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurablePhi
import Definitions.hex_16.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormLeOfDet
import Definitions.hex_32.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinMuUnconditional
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_7c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SquareIntegrableSingularMetricOrderOne
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.FreeWeightInFF
open Filter GlobalTheory.Up GlobalTheory.Up.DivInFFPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable (Xa : ArchInM X) (Fl : FlatM X Xa) (G : Wt X.Ψ r)

theorem GlobalTheory.FreeWeightInFF.inFF_sub {T : ℕ} (hT1 : 1 ≤ T) (hnT : nd X ≤ T) {x0 : Frame X.Ψ r} (ho : IsOrth X x0)
    {FF : Set (V (nd X))} (hF : IsFundSet X x0 FF) {f g : Frame X.Ψ r → ℂ}
    (hf : X.IsSec (G + T • Xa.L) f) (hg : X.IsSec (G + T • Xa.L) g)
    (hfi : ∫⁻ z in FF, ENNReal.ofReal (X.pnorm (G + T • Xa.L) f (cpt X x0 z) ^ 2 *
      (∑ k, X.pnorm Xa.L (Xa.w k) (cpt X x0 z) ^ 2) ^ (-(T : ℝ))) ∂muF X x0 < ⊤)
    {C : ℝ} (hC : ∀ x ∈ X.dom,
      X.pnorm (G + T • Xa.L) g x ^ 2 ≤ C * (∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2) ^ T)
    (hvan : VanS X Fl.xs Fl.s (T - nd X) (fun x => f x - g x)) :
    InFF X x0 (Wfree Xa Fl G T) FF (fun x => f x - g x) := by sorry
