-- Prove2me | Theorems.hex_e5.hex_7b.Thm_GlobalTheory_AbLaw_Dehom_divPow_zero
-- name    : GlobalTheory.AbLaw.Dehom.divPow_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:31:38.090742+00:00
-- url     : https://prove2.me/theorems/e57b406c-e196-42d8-8206-f5bdf4052e39
-- title:
--   Dehom: div Pow zero
-- statement:
--   The Dehom construction uses the div Pow zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsDehomogenisationTwistedChart.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsDehomogenisationTwistedChart.lean#L63-L65

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_8d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_TwistedSectionsLocaliseToChartsStatement
import Definitions.hex_1b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsDehomogenisationTwistedChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.Dehom
open SecOn
variable {Y : Scheme.{0}} {M H : LB Y} {V : Y.Opens}

theorem GlobalTheory.AbLaw.Dehom.divPow_zero (σ : LB.Sec H) (h : V ≤ nonzeroLocus σ) (x : SecOn (tw M H 0) V) :
    divPow M σ h 0 x = x := by sorry
