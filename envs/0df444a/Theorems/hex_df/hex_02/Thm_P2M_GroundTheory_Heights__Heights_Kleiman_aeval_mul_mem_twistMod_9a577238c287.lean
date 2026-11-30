-- Prove2me | Theorems.hex_df.hex_02.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_aeval_mul_mem_twistMod_9a577238c287
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_aeval_mul_mem_twistMod_9a577238c287
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T08:01:04.526828+00:00
-- url     : https://prove2.me/theorems/df02ef3b-ccc2-5187-b958-19dfa2aced90
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman aeval mul mem twist Mod 9a577238c287: P2 M Ground Theory Heights  Heights Kleiman aeval mul mem twist Mod 9a577238c287
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman aeval mul mem twist Mod 9a577238c287 construction uses the P2 M Ground Theory Heights  Heights Kleiman aeval mul mem twist Mod 9a577238c287 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepDataJProper.lean#L52-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepDataJProper.lean#L52-L63

import Mathlib
import Definitions.hex_70.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsStepTwo
import Definitions.hex_17.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepDataJProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_aeval_mul_mem_twistMod_9a577238c287 {I : Chart x} {G : Poly S N} {b : ℕ} (hG : G.IsHomogeneous b) {a : ℤ}
    {o : Ω} (ho : o ∈ twistMod S x a I) : aeval x G * o ∈ twistMod S x (a + b) I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«aeval_mul_mem_twistMod» := P2M_GroundTheory_Heights__Heights_Kleiman_aeval_mul_mem_twistMod_9a577238c287
