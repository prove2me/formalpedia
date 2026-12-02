-- Prove2me | Theorems.hex_f3.hex_2f.Thm_P2M_GroundTheory_Arith_SchemeCoh_lambdaMap_theta__9a907572274c
-- name    : P2M_GroundTheory_Arith_SchemeCoh_lambdaMap_theta__9a907572274c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:19:36.302323+00:00
-- url     : https://prove2.me/theorems/f32f0719-f3df-5ec3-8659-c955a64d98f7
-- title:
--   P2 M Ground Theory Arith Scheme Coh lambda Map theta  9a907572274c: P2 M Ground Theory Arith Scheme Coh lambda Map theta  9a907572274c
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh lambda Map theta  9a907572274c construction uses the P2 M Ground Theory Arith Scheme Coh lambda Map theta  9a907572274c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesSections.lean#L151-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesSections.lean#L151-L176

import Mathlib
import Definitions.hex_0a.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheafBase
import Definitions.hex_92.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackBaseChange
import Definitions.hex_ea.hex_98.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSections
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
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
noncomputable section
variable {A : Type u} [CommRing A] {I : Ideal A} {X : Scheme.{u}} [X.Over (Spec (.of A))]
  {F : X.Modules} {V : X.Opens}
variable (hF : IsCoherent F) (hV : IsAffineOpen V)
include hF hV

theorem P2M_GroundTheory_Arith_SchemeCoh_lambdaMap_theta__9a907572274c (y : Γ((Scheme.Modules.pullback (reesPr I X)).obj F, reesPr I X ⁻¹ᵁ V)) :
    lambdaMap I F V (theta₁ hF hV y) = unitB I F V y := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«lambdaMap_theta₁» := P2M_GroundTheory_Arith_SchemeCoh_lambdaMap_theta__9a907572274c
