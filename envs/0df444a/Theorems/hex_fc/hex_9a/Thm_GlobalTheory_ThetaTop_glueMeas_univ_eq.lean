-- Prove2me | Theorems.hex_fc.hex_9a.Thm_GlobalTheory_ThetaTop_glueMeas_univ_eq
-- name    : GlobalTheory.ThetaTop.glueMeas_univ_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T19:28:04.054248+00:00
-- url     : https://prove2.me/theorems/fc9aef0e-50e7-5745-846a-5e83179c2add
-- title:
--   Theta Top: glue Meas univ eq
-- statement:
--   The Theta Top construction uses the glue Meas univ eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopFormIntegralDegree.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopFormIntegralDegree.lean#L22-L28

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_25.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasChernIntegralOfEqMul
import Definitions.hex_52.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopFormIntegralDegree
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaTop

theorem GlobalTheory.ThetaTop.glueMeas_univ_eq {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ} {ι : Type*}
    (e : ι → OpenPartialHomeomorph X (ReciprocityTheory.L2DbarEstimates.V n)) {ρ ρ' : ι → X → ℝ≥0∞} {a : ℝ≥0∞} (ha : a ≠ ⊤)
    (h : ∀ i, ∀ y ∈ (e i).source, ρ i y = a * ρ' i y) :
    ChartGlue.glueMeas e ρ univ = a * ChartGlue.glueMeas e ρ' univ := by sorry
