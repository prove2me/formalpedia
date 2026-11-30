-- Prove2me | Theorems.hex_ec.hex_16.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_geoNum_linPrime_613b46b72998
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_geoNum_linPrime_613b46b72998
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:43:27.539459+00:00
-- url     : https://prove2.me/theorems/ec1686bd-ae2f-5936-9f12-f9b0f67cfe83
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric geo Num lin Prime 613b46b72998: P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric geo Num lin Prime 613b
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric geo Num lin Prime 613b46b72998 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric geo Num lin Prime 613b46b72998 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoSecond.lean#L81-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoSecond.lean#L81-L104

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_b8.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoSecond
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalSecondGeometric
variable {T : Type} [Fintype T] {k : Type} [Field k]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_geoNum_linPrime_613b46b72998 (hCut : LinPrimeCut.Statement) (hBase : LinPrimeBase.Statement) :
    ∀ (n : ℕ) (α : T → k) (M : T → Fin (n + 1) → k), Submodule.span ℤ (Set.range α) = ⊤ → LinFormsIndep M →
      geoNum n (linPrime α M) (fun _ => degSecond) = ((Module.length ℤ k).toNat : ℤ)
  := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalSecondGeometric».«geoNum_linPrime» := P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_geoNum_linPrime_613b46b72998
