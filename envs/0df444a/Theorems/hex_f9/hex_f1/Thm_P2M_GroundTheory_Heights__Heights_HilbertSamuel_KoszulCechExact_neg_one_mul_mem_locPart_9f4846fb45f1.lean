-- Prove2me | Theorems.hex_f9.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_neg_one_mul_mem_locPart_9f4846fb45f1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_neg_one_mul_mem_locPart_9f4846fb45f1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:10:00.744324+00:00
-- url     : https://prove2.me/theorems/f9f15b01-35c0-5150-bc02-1397caf0ead2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact neg one mul mem loc Part 9f4846fb45f1: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact neg one mul mem loc Par
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact neg one mul mem loc Part 9f4846fb45f1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact neg one mul mem loc Part 9f4846fb45f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L224-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L224-L228

import Mathlib
import Definitions.hex_bd.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCechExact
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_29.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KoszulCech
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechExact
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)] {V : Ideal (MRingOver S ι)} {R : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_neg_one_mul_mem_locPart_9f4846fb45f1 {T : Submonoid (MRingOver S ι)} {c : K → ℤ}
    {x : LocalizedModule T (MRingOver S ι ⧸ V)} (hx : x ∈ KH.locPart ι (KH.quotPart S V) T c) :
    (-1 : LocalizedModule T (MRingOver S ι ⧸ V)) * x ∈ KH.locPart ι (KH.quotPart S V) T c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechExact».«neg_one_mul_mem_locPart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_neg_one_mul_mem_locPart_9f4846fb45f1
