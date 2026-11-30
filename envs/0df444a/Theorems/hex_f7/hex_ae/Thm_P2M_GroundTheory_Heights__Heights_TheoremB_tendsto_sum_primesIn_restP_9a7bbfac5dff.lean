-- Prove2me | Theorems.hex_f7.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_tendsto_sum_primesIn_restP_9a7bbfac5dff
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_tendsto_sum_primesIn_restP_9a7bbfac5dff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:55:10.565567+00:00
-- url     : https://prove2.me/theorems/f7aeb758-d32e-5b32-950e-f1091a2f0488
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B tendsto sum primes In rest P 9a7bbfac5dff: P2 M Ground Theory Heights  Heights Theorem B tendsto sum primes In rest P 9a7bbfac5dff
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B tendsto sum primes In rest P 9a7bbfac5dff construction uses the P2 M Ground Theory Heights  Heights Theorem B tendsto sum primes In rest P 9a7bbfac5dff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/TendstoSumPrimesInRestP.lean#L11-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/TendstoSumPrimesInRestP.lean#L11-L38

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_53.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_TendstoSumPrimesInRestP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open Finset Filter Topology

theorem P2M_GroundTheory_Heights__Heights_TheoremB_tendsto_sum_primesIn_restP_9a7bbfac5dff {d : IndexData} (S : EndSystem d) (B0 : ℕ)
    (Q : ℕ → Fin d.f → XPoly d)
    (h : Summable (fun p : primesAbove S B0 => |rest₂ d S.vol p (S.frob p) Q|)) :
    Tendsto (fun B : ℕ => ∑ p ∈ primesIn S B0 B, rest₂ d S.vol p (S.frob p) Q) atTop
      (𝓝 (restTot S B0 Q)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«tendsto_sum_primesIn_restP» := P2M_GroundTheory_Heights__Heights_TheoremB_tendsto_sum_primesIn_restP_9a7bbfac5dff
