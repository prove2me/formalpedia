-- Prove2me | Theorems.hex_f3.hex_18.Thm_P2M_GroundTheory_Arith_SchemeCoh_towerComp_formal_Q_val_a7507fbcbafc
-- name    : P2M_GroundTheory_Arith_SchemeCoh_towerComp_formal_Q_val_a7507fbcbafc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:20:06.114992+00:00
-- url     : https://prove2.me/theorems/f3182d03-0a9a-5fff-9234-1ff71d73848a
-- title:
--   P2 M Ground Theory Arith Scheme Coh tower Comp formal Q val a7507fbcbafc: P2 M Ground Theory Arith Scheme Coh tower Comp formal Q val a7507fbcbafc
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh tower Comp formal Q val a7507fbcbafc construction uses the P2 M Ground Theory Arith Scheme Coh tower Comp formal Q val a7507fbcbafc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalFunctions.lean#L52-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalFunctions.lean#L52-L65

import Mathlib
import Definitions.hex_12.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalVanish
import Definitions.hex_b8.hex_b8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCompare
import Definitions.hex_9c.hex_b9.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasExtInstances
import Definitions.hex_6a.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalFunctions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] {F : X.Modules}

theorem P2M_GroundTheory_Arith_SchemeCoh_towerComp_formal_Q_val_a7507fbcbafc (q n : ℕ) : ∀ (c : ℕ) (y : formalQ I F q (n + c)),
    ((towerComp (E := fun m => formalQ I F q m) (formalτQ I F q) n c y : formalQ I F q n) :
      Sheaf.H.{u} (modulesAb (idealPow I F (n + 1))) (q + 1)) =
      H.linearMap A (transMap I F n c) (q + 1) y
  := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«towerComp_formalτQ_val» := P2M_GroundTheory_Arith_SchemeCoh_towerComp_formal_Q_val_a7507fbcbafc
