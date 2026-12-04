-- Prove2me | Theorems.hex_ea.hex_0b.Thm_GroundTheory_ProfCoh_coe_kummerTorsHom_apply
-- name    : GroundTheory.ProfCoh.coe_kummerTorsHom_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:03:58.795748+00:00
-- url     : https://prove2.me/theorems/ea0b07a4-4c1f-5988-8aa0-02fac7f90776
-- title:
--   Prof Coh: coe kummer Tors Hom apply
-- statement:
--   The Prof Coh construction uses the coe kummer Tors Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/KummerSeq.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/KummerSeq.lean#L55-L58

import Mathlib
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
import Definitions.hex_14.hex_95.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_KummerSeq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
noncomputable section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) {T O : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep T] [IsDiscreteRep O]
  {n : ℕ} {f : T ⟶ O} {w : f ≫ (n • 𝟙 O) = 0} (hS : (ShortComplex.mk f (n • 𝟙 O) w).ShortExact)

theorem GroundTheory.ProfCoh.coe_kummerTorsHom_apply (i : ℕ) (x : cohomology (Rep.res N.subtype T) i) :
    ((kummerTorsHom N hS i x : TorsN _ n) : cohomology (Rep.res N.subtype O) i) =
      (cohomologyMap ((Rep.resFunctor N.subtype).map f) i).hom x := by sorry

attribute [defeq] GroundTheory.ProfCoh.coe_kummerTorsHom_apply
