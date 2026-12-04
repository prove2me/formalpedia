-- Prove2me | Theorems.hex_ff.hex_44.Thm_GlobalTheory_HolChartLift_exists_hol_frame
-- name    : GlobalTheory.HolChartLift.exists_hol_frame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:32.120137+00:00
-- url     : https://prove2.me/theorems/ff4462d2-dace-5b8b-9c99-914b66fe3087
-- title:
--   Hol Chart Lift: exists hol frame
-- statement:
--   The Hol Chart Lift construction uses the exists hol frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsFramesOfHolPeriods.lean#L75-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsFramesOfHolPeriods.lean#L75-L121

import Mathlib
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_00.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_IsStrictDom
import Definitions.hex_7b.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPfC
import Definitions.hex_52.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPfA
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_25.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PeriodEqTriangularOrthonormal
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ImNegOfFramePeriodVector
import Definitions.hex_c2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsHolomorphicPeriodsAdapted
import Definitions.hex_d8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularFrameChangeOfTriangularPeriod
import Definitions.hex_51.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDifferentiableOnTorsSq
import Definitions.hex_c1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFramesOfHolPeriods
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HolChartLift
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up
open GlobalTheory.TorsionHolomorphic
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {W : Type} [NormedAddCommGroup W]
  [NormedSpace ℂ W]

theorem GlobalTheory.HolChartLift.exists_hol_frame (Ψ : Finset (E →+* ℂ)) (q : ℕ) {B : Set W} (hB : IsOpen B) (x : W → Frame Ψ r)
    (hx : ∀ b ∈ B, ∀ τ, (mat (x b) τ).det ≠ 0)
    (hcol : ∀ τ a (j : Fin r), (j : ℕ) < q → DifferentiableOn ℂ (fun b => mat (x b) τ a j) B)
    (hrow : ∀ τ (i : Fin r) a, ¬ (i : ℕ) < q → DifferentiableOn ℂ (fun b => (mat (x b) τ)⁻¹ i a) B)
    {b₀ : W} (hb₀ : b₀ ∈ B) :
    ∃ (B₁ : Set W) (x' : W → Frame Ψ r), IsOpen B₁ ∧ b₀ ∈ B₁ ∧ B₁ ⊆ B ∧ DifferentiableOn ℂ x' B₁ ∧
      ∀ b ∈ B₁, ∃ β ∈ Bor Ψ r, x' b = rmul (x b) β := by sorry
