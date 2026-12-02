-- Prove2me | Theorems.hex_f7.hex_15.Thm_GroundTheory_Arith_SchemeCoh_unitB_unitPr_smul
-- name    : GroundTheory.Arith.SchemeCoh.unitB_unitPr_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:19:36.737496+00:00
-- url     : https://prove2.me/theorems/f71501cd-7683-55ea-a536-36e5d2fe7f60
-- title:
--   Scheme Coh: unit B unit Pr smul
-- statement:
--   The Scheme Coh construction uses the unit B unit Pr smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesSections.lean#L129-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesSections.lean#L129-L132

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

theorem GroundTheory.Arith.SchemeCoh.unitB_unitPr_smul (c : Γ(X, V)) (m : Γ(F, V)) :
    unitB I F V (unitPr I F V (c • m)) = polyInl I V c • unitB I F V (unitPr I F V m) := by sorry
