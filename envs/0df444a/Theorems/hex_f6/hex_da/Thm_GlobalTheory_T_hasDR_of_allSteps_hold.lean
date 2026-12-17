-- Prove2me | Theorems.hex_f6.hex_da.Thm_GlobalTheory_T_hasDR_of_allSteps_hold
-- name    : GlobalTheory.T.hasDR_of_allSteps_hold
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:36:05.431914+00:00
-- url     : https://prove2.me/theorems/f6da28bf-9066-5f6f-9f5a-692df946a198
-- title:
--   T: has DR of all Steps hold
-- statement:
--   The T construction uses the has DR of all Steps hold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasDROfAllStepsHoldStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasDROfAllStepsHoldStatement.lean#L6-L7

import Mathlib
import Definitions.hex_48.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDROfAllStepsHold
import Definitions.hex_15.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EpsZeroCompOfIsTanAtG
import Definitions.hex_86.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDROfAllStepsHoldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasDR_of_allSteps_hold : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ), p.Prime → (p : ℂ) ∈ W.nonunits → ∀ (Y : LocalSystem Xo p W) (i₀ : Idx H p), ∀ (Z Z' : Mdl Y i₀), (∀ σ, Z'.ty σ = Finset.range (Dw.mult σ + 1)) → (∀ t ∈ allSteps (Lat.top Z), Step.Holds t Z') → HasDR Z' := by sorry
