-- Prove2me | Theorems.hex_ed.hex_76.Thm_GlobalTheory_ArcQ_eval_factors_through_cdvr
-- name    : GlobalTheory.ArcQ.eval_factors_through_cdvr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:24:22.95745+00:00
-- url     : https://prove2.me/theorems/ed76422d-4b87-59cb-801c-9971df4cd43b
-- title:
--   Arc Q: eval factors through cdvr
-- statement:
--   The Arc Q construction uses the eval factors through cdvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsFactorOfMemRange.lean#L80-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsFactorOfMemRange.lean#L80-L131

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFactorOfMemRange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
noncomputable section
open GlobalTheory GlobalTheory.ArcQ

theorem GlobalTheory.ArcQ.eval_factors_through_cdvr : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (Tv T' : CDVR) (ϖ : Tv.V) (K : Type) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] (ιT : Tv.Fr →+* K) (j : Tv.V →+* T'.V) (i' : T'.Fr →+* K), ϖ ≠ 0 → (∀ v, i' (algebraMap T'.V T'.Fr (j v)) = ιT (algebraMap Tv.V Tv.Fr v)) → (∀ x : T'.Fr, ‖i' x‖ ≤ 1 ↔ x ∈ Set.range (algebraMap T'.V T'.Fr)) → ∀ (t : T'.V) (Y : ArcLt Dw → T'.V) (ev : ArcSR Dw Tv.V ϖ →+* K), ‖i' (algebraMap T'.V T'.Fr t)‖ < 1 → (∀ p : PowerSeries Tv.V, ev (arcιR Dw Tv.V ϖ p) = ∑' k : ℕ, ιT (algebraMap Tv.V Tv.Fr (PowerSeries.coeff k p)) * i' (algebraMap T'.V T'.Fr t) ^ k) → (∀ x, ev (arcXR Dw Tv.V ϖ x) = i' (algebraMap T'.V T'.Fr (Y x))) → ∃ (e₀ : PowerSeries Tv.V →+* T'.V) (e₁ : ArcSR Dw Tv.V ϖ →+* T'.Fr), e₀.comp (PowerSeries.C (R := Tv.V)) = j ∧ e₁.comp (arcιR Dw Tv.V ϖ) = (algebraMap T'.V T'.Fr).comp e₀ ∧ (∀ x, e₁ (arcXR Dw Tv.V ϖ x) = algebraMap T'.V T'.Fr (Y x)) ∧ i'.comp e₁ = ev := by sorry
