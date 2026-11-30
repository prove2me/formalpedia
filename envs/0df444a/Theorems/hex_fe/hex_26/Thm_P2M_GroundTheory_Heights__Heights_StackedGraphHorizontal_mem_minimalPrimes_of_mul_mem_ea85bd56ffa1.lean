-- Prove2me | Theorems.hex_fe.hex_26.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mem_minimalPrimes_of_mul_mem_ea85bd56ffa1
-- name    : P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mem_minimalPrimes_of_mul_mem_ea85bd56ffa1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:57:58.66122+00:00
-- url     : https://prove2.me/theorems/fe266e2b-6aee-5197-9aee-d2fa93a96232
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Graph Horizontal mem minimal Primes of mul mem ea85bd56ffa1: P2 M Ground Theory Heights  Heights Stacked Graph Horizontal mem minimal Primes of mul mem ea85
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Graph Horizontal mem minimal Primes of mul mem ea85bd56ffa1 construction uses the P2 M Ground Theory Heights  Heights Stacked Graph Horizontal mem minimal Primes of mul mem ea85bd56ffa1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphHorizontal.lean#L70-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphHorizontal.lean#L70-L74

import Mathlib
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphHorizontal

theorem P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mem_minimalPrimes_of_mul_mem_ea85bd56ffa1 {A : Type*} [CommRing A] {I W : Ideal A} {f g s s' : A} (hs : s ∉ W)
    (hs' : s' ∉ W) (hsg : s * g ∈ I ⊔ Ideal.span {f}) (hsf : s' * f ∈ I ⊔ Ideal.span {g})
    (hW : W ∈ (I ⊔ Ideal.span {f}).minimalPrimes) : W ∈ (I ⊔ Ideal.span {g}).minimalPrimes := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedGraphHorizontal».«mem_minimalPrimes_of_mul_mem» := P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mem_minimalPrimes_of_mul_mem_ea85bd56ffa1
