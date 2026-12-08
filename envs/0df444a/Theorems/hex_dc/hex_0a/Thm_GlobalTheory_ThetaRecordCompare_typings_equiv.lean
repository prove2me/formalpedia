-- Prove2me | Theorems.hex_dc.hex_0a.Thm_GlobalTheory_ThetaRecordCompare_typings_equiv
-- name    : GlobalTheory.ThetaRecordCompare.typings_equiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:59:31.820659+00:00
-- url     : https://prove2.me/theorems/dc0a8518-6222-54f3-a0f1-d32db7c195ad
-- title:
--   Theta Record Compare: typings equiv
-- statement:
--   The Theta Record Compare construction uses the typings equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameThetaConstPos.lean#L884-L900
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameThetaConstPos.lean#L884-L900

import Mathlib
import Definitions.hex_b0.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BasePsiLeviLowerBound
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_ff.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CuspStatementPf
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_b0.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaWeightedNorm
import Definitions.hex_be.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CfwMOfExtraBounds
import Definitions.hex_01.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_BasePsiLeviLowerBound
import Definitions.hex_cb.hex_66.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameThetaConstPos
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_FrameThetaCompare_bdd_of_upper
import Theorems.hex_24.hex_eb.Thm_GlobalTheory_FrameThetaCompare_card_pos
import Theorems.hex_42.hex_93.Thm_GlobalTheory_FrameThetaCompare_chart_smooth
import Theorems.hex_e3.hex_ce.Thm_GlobalTheory_FrameThetaCompare_curvDe_eq_omRh
import Theorems.hex_ab.hex_b9.Thm_GlobalTheory_FrameThetaCompare_curvDe_nonneg
import Theorems.hex_f4.hex_88.Thm_GlobalTheory_FrameThetaCompare_curv_lin
import Theorems.hex_41.hex_50.Thm_GlobalTheory_FrameThetaCompare_lower_iff
import Theorems.hex_40.hex_17.Thm_GlobalTheory_FrameThetaCompare_mem_SS_iff
import Theorems.hex_20.hex_ff.Thm_GlobalTheory_FrameThetaCompare_smooth_of_chart
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_FrameThetaCompare_transfer
import Theorems.hex_3c.hex_a4.Thm_GlobalTheory_FrameThetaCompare_upper_iff
import Theorems.hex_0a.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_upper_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates Topology
open scoped ContDiff
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightedNorm
open GlobalTheory.FrameThetaCompare (transfer curv_lin diagForm chart_smooth smooth_of_chart mem_SS_iff lower_iff
  upper_iff bdd_of_upper curvDe_eq_omRh curvDe_nonneg card_pos)
open GlobalTheory GlobalTheory.ThetaRecordCompare
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.ThetaRecordCompare.typings_equiv (X : Data E r) :
    (∀ u, IsInv X u ↔ IsInvFn X u) ∧
    (∀ x0 u z ξ, levi X x0 u z ξ = leviM X u x0 z ξ) ∧
    (∀ ps a, 0 ≤ a → (CuspDecay X ps a ↔ cfwM X ps a)) ∧
    (∃ e : {I : ThetaIn X // CuspTwo I} ≃
        {q : ArchInM X × ℝ × ℝ × ℝ × ℝ // Explicit q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2},
      ∀ I, Agree I.1 (e I).1.1 ∧ (e I).1.2 = (I.1.RR, I.1.dp, I.1.qp, I.1.η)) ∧
    (∀ I : ThetaIn X, (∃ A : ArchInM X, Agree I A) ↔ CuspTwo I) ∧
    (∀ A : ArchInM X, (∃ I : ThetaIn X, Agree I A) ↔ Side A) ∧
    ∀ (I : ThetaIn X) (A : ArchInM X), Agree I A → I.be = monoM X ![A.et, A.th1] ![2, A.i * A.g0] := by sorry
