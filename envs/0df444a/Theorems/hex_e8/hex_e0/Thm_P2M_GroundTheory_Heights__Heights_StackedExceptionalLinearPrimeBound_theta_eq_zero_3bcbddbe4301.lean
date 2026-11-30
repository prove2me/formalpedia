-- Prove2me | Theorems.hex_e8.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_theta_eq_zero_3bcbddbe4301
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_theta_eq_zero_3bcbddbe4301
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:42:21.824462+00:00
-- url     : https://prove2.me/theorems/e8e0e7bc-9b32-5cd8-aaab-04dc1e80bd88
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound theta eq zero 3bcbddbe4301: P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound theta eq zero 3bcbddbe
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound theta eq zero 3bcbddbe4301 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound theta eq zero 3bcbddbe4301 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcLinPrimeLe.lean#L180-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcLinPrimeLe.lean#L180-L183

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
variable {F F' : HermLattice K i} (P : Ideal (MRing (stackedBlocks T))) [P.IsPrime]
variable {P}

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_theta_eq_zero_3bcbddbe4301 {b : Module.Basis T ℤ (dualLattice F)} {b' : Module.Basis T ℤ (dualLattice F')}
    {a : T → ℤ} (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) (hP : stackedBase b' a ≤ P) {c : T}
    (μ : 𝓞 K) (h : algebraMap (𝓞 K) K μ • (b' c : Fin i → K) ∈ dualLattice F) : theta P b' c μ = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalLinearPrimeBound».«theta_eq_zero» := P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_theta_eq_zero_3bcbddbe4301
