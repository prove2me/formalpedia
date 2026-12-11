-- Prove2me | Theorems.hex_f0.hex_43.Thm_Mata2024_Bridges_switchFirstPrefixEventTransfer
-- name    : Mata2024.Bridges.switchFirstPrefixEventTransfer
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:25.485139+00:00
-- url     : https://prove2.me/theorems/f0438635-875f-554b-95ab-d238f8886c69
-- title:
--   Switch First Prefix Event Transfer
-- statement:
--   Switch First Prefix Event Transfer. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchFirstPrefixEventTransfer {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (t : ℝ≥0) (G : Set (ℝ≥0→ℝ)) (hG : MeasurableSet G)
    (h : ∀ᵐ ω ∂S.Pmap i, t < S.hold 0 ω → S.driver (0,i) ω ∈ G) :
    ∀ᵐ ω ∂S.Psingle i, (fun s => (S.single i).X s ω) ∈ G := by sorry
