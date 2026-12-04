-- Prove2me | Theorems.hex_db.hex_d2.Thm_GlobalTheory_FlatPoints_exists_flat
-- name    : GlobalTheory.FlatPoints.exists_flat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:10:30.76447+00:00
-- url     : https://prove2.me/theorems/dbd2b916-37b0-502f-b772-966cae88ea73
-- title:
--   Flat Points: exists flat
-- statement:
--   The Flat Points construction uses the exists flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/SumNormSqOrbit.lean#L58-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/SumNormSqOrbit.lean#L58-L154

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_c5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsCompactOfLeSumPnormSq
import Definitions.hex_ee.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_EventuallySplit
import Definitions.hex_fe.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SumNormSqOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.FlatPoints
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.FlatPoints.exists_flat : LineBundleFirstBoundGlobalGeneration (E := E) → MahlerCompactnessCriterion (E := E) → ∀ (r : ℕ) (X : Data E r) (Xa : ArchInM X) (t : Fin (nd X + 1) → Fin Xa.N → ℂ),
    let sf : Fin (nd X + 1) → Frame X.Ψ r → ℂ := fun i x => ∑ j, t i j * Xa.w j x
    (∃ K : ℝ, ∀ x ∈ X.dom, ∑ k, ‖Xa.w k x‖ ^ 2 ≤ K * ∑ i, ‖sf i x‖ ^ 2) →
    (∃ ε c0 : ℝ, 0 < ε ∧ 0 < c0 ∧ ∀ x ∈ X.dom, ∑ i : Fin (nd X), ‖sf i.succ x‖ ^ 2 < ε * ‖sf 0 x‖ ^ 2 →
      c0 ≤ ∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2) →
    (∀ x ∈ X.dom, (∀ k : Fin (nd X), sf k.succ x = 0) → (fderiv ℂ (fun z : V (nd X) => (WithLp.toLp 2 fun k =>
      sf k.succ (cpt X x z) / sf 0 (cpt X x z) : V (nd X))) 0).det ≠ 0) →
    ∃ Fl : FlatM X Xa, Fl.w0 = sf 0 ∧ Fl.s = fun k => sf k.succ := by sorry
