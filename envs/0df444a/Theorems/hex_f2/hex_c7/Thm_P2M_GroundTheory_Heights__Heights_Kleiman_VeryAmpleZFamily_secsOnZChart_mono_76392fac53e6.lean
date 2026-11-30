-- Prove2me | Theorems.hex_f2.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZFamily_secsOnZChart_mono_76392fac53e6
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZFamily_secsOnZChart_mono_76392fac53e6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:59:01.279214+00:00
-- url     : https://prove2.me/theorems/f2c7a7c0-2b75-4804-83c0-f30e13fba6db
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Very Ample ZFamily secs On ZChart mono 76392fac53e6: P2 M Ground Theory Heights  Heights Kleiman Very Ample ZFamily secs On ZChart mono 76392fac53e6
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Very Ample ZFamily secs On ZChart mono 76392fac53e6 construction uses the P2 M Ground Theory Heights  Heights Kleiman Very Ample ZFamily secs On ZChart mono 76392fac53e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmpleZFamily.lean#L139-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmpleZFamily.lean#L139-L152

import Mathlib
import Definitions.hex_45.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleZFamilySt
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_0e.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleZFamily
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
universe u v w
open GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleZFamily
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {E : Type v} [AddCommGroup E] [Module Ω E] [Module S E] [IsScalarTower S Ω E]
  {r : ℕ} {h : Fin (r + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZFamily_secsOnZChart_mono_76392fac53e6 (F : SubSystem S x E) (H : SubSystem S x Ω) (I : Chart x)
    (hh : ∀ l, h l ∈ H.sub I) {J J' : Chart h} (hJ : J.1 ⊆ J'.1) {e : E}
    (he : e ∈ secsOnZChart F H h I J) : e ∈ secsOnZChart F H h I J' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«VeryAmpleZFamily».«secsOnZChart_mono» := P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZFamily_secsOnZChart_mono_76392fac53e6
