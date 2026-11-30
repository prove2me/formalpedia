-- Prove2me | Theorems.hex_f2.hex_99.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZColumns_mono_afd05f439d9c
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZColumns_mono_afd05f439d9c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T08:01:58.770934+00:00
-- url     : https://prove2.me/theorems/f2995baf-655f-4791-8225-58374dd4736b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Very Ample ZColumns mono afd05f439d9c: P2 M Ground Theory Heights  Heights Kleiman Very Ample ZColumns mono afd05f439d9c
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Very Ample ZColumns mono afd05f439d9c construction uses the P2 M Ground Theory Heights  Heights Kleiman Very Ample ZColumns mono afd05f439d9c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmpleZColumns.lean#L120-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmpleZColumns.lean#L120-L133

import Mathlib
import Definitions.hex_22.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleZColumnsSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_00.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZColumnsCechPartition
import Definitions.hex_9d.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleZColumns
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
noncomputable section
universe u v w
open GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleZColumns
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {E : Type v} [AddCommGroup E] [Module Ω E] [Module S E] [IsScalarTower S Ω E]
  {r : ℕ}
variable {G : SubSystem S x E} {H : SubSystem S x Ω} {h : Fin (r + 1) → Ω} {I : Chart x}
omit [IsScalarTower S Ω E]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZColumns_mono_afd05f439d9c (hH : ∀ j, h j ∈ H.sub I) {J J' : Chart h} (hJJ' : J.1 ⊆ J'.1) :
    secsOnZChart G H h I J ≤ secsOnZChart G H h I J' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«VeryAmpleZColumns».«mono» := P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZColumns_mono_afd05f439d9c
