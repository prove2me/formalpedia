-- Prove2me | Theorems.hex_f0.hex_86.Thm_GlobalTheory_Points_tendsto_valR_of_closure
-- name    : GlobalTheory.Points.tendsto_valR_of_closure
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:16:38.076285+00:00
-- url     : https://prove2.me/theorems/f086f491-cf01-5c75-bd23-b1ef52477aa3
-- title:
--   Points: tendsto val R of closure
-- statement:
--   The Points construction uses the tendsto val R of closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemRangeCompIffOfIsClosedImmersion.lean#L366-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemRangeCompIffOfIsClosedImmersion.lean#L366-L386

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CommRingCat.HomTopology
variable {C : Type} [CommRing C] [TopologicalSpace C] {X Y : Scheme.{0}}
variable [IsTopologicalRing C]

theorem GlobalTheory.Points.tendsto_valR_of_closure {B : Type*} {e : B → (Sp C ⟶ X)} {l : Filter B} {x : Sp C ⟶ X}
    {U : X.Opens} (hx : ⊤ ≤ x ⁻¹ᵁ U) (hl : ∀ᶠ b in l, ⊤ ≤ e b ⁻¹ᵁ U) {s : Set Γ(X, U)}
    (H : ∀ f ∈ s, Tendsto (fun b => valR (e b) U f) l (𝓝 (valR x U f))) {f : Γ(X, U)}
    (hf : f ∈ Subring.closure s) : Tendsto (fun b => valR (e b) U f) l (𝓝 (valR x U f)) := by sorry
