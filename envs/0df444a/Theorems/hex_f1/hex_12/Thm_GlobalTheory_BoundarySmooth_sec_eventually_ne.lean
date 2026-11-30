-- Prove2me | Theorems.hex_f1.hex_12.Thm_GlobalTheory_BoundarySmooth_sec_eventually_ne
-- name    : GlobalTheory.BoundarySmooth.sec_eventually_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:25:46.601508+00:00
-- url     : https://prove2.me/theorems/f1129c3d-1a11-444f-941a-87cca3b3a2c3
-- title:
--   Boundary Smooth: sec eventually ne
-- statement:
--   The Boundary Smooth construction uses the sec eventually ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialBoundarySmooth.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialBoundarySmooth.lean#L24-L33

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialBoundarySmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal ContDiff Topology
open GlobalTheory GlobalTheory.BoundarySmooth
variable {d : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.BoundarySmooth.sec_eventually_ne (A : FinHolAtlas d X) (L : LocPot X) (s : X → X → ℂ)
    (hs : IsSection A L s) (y0 : X) (h0 : s y0 y0 ≠ 0) : ∀ᶠ z in 𝓝 y0, s z z ≠ 0 := by sorry
