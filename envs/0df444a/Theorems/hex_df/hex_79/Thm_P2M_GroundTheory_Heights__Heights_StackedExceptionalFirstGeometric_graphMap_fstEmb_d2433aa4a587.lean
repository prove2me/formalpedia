-- Prove2me | Theorems.hex_df.hex_79.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_graphMap_fstEmb_d2433aa4a587
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_graphMap_fstEmb_d2433aa4a587
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:57:53.498558+00:00
-- url     : https://prove2.me/theorems/df794d7b-5f25-5e54-a8ff-e10cecaaac35
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric graph Map fst Emb d2433aa4a587: P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric graph Map fst Emb d2433a
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric graph Map fst Emb d2433aa4a587 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric graph Map fst Emb d2433aa4a587 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L159-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L159-L167

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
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
  Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {T : Type} [Fintype T] [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_graphMap_fstEmb_d2433aa4a587 (P : Ideal (MRing (dualBlocks T))) (g : (Σ _ : Unit, T) → MRing (dualBlocks T))
    (f : MRing (dualBlocks T)) : graphMap P g (fstEmb f) = C (Ideal.Quotient.mk P f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalFirstGeometric».«graphMap_fstEmb» := P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_graphMap_fstEmb_d2433aa4a587
