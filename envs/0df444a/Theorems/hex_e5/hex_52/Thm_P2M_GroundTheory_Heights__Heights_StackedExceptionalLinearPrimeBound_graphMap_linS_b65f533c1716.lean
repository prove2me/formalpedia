-- Prove2me | Theorems.hex_e5.hex_52.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_graphMap_linS_b65f533c1716
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_graphMap_linS_b65f533c1716
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:43:14.138279+00:00
-- url     : https://prove2.me/theorems/e55262d8-9264-4ffd-8fc3-a710e263e951
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound graph Map lin S b65f533c1716: P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound graph Map lin S b65f
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound graph Map lin S b65f533c1716 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound graph Map lin S b65f533c1716 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcLinPrimeLe.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcLinPrimeLe.lean#L41-L47

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_70.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualCotangentKer
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_cc.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcLinPrimeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalLinearPrimeBound
open StackedExceptionalFirstGeometric
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_graphMap_linS_b65f533c1716 {F' : HermLattice K i} (b' : Module.Basis T ℤ (dualLattice F')) (a : T → ℤ) (m : T → ℤ) :
    graphMap (dualIdeal b') (linForm (stackedDiag a)) (linS m) =
      C (Ideal.Quotient.mk (dualIdeal b') (linD fun s => m s * a s)) * X () := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalLinearPrimeBound».«graphMap_linS» := P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_graphMap_linS_b65f533c1716
