-- Prove2me | Theorems.hex_f9.hex_84.Thm_P2M_GroundTheory_Arith_SchemeCoh_idealPow__reesDeg_11a749397820
-- name    : P2M_GroundTheory_Arith_SchemeCoh_idealPow__reesDeg_11a749397820
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:33:45.042596+00:00
-- url     : https://prove2.me/theorems/f98426f5-9661-521d-a022-1d9359c19f62
-- title:
--   P2 M Ground Theory Arith Scheme Coh ideal Pow  rees Deg 11a749397820: P2 M Ground Theory Arith Scheme Coh ideal Pow  rees Deg 11a749397820
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh ideal Pow  rees Deg 11a749397820 construction uses the P2 M Ground Theory Arith Scheme Coh ideal Pow  rees Deg 11a749397820 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalDegree.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalDegree.lean#L99-L102

import Mathlib
import Definitions.hex_48.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesNatural
import Definitions.hex_4b.hex_70.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdealMul
import Definitions.hex_39.hex_e4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CechFamily
import Definitions.hex_d3.hex_6e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalDegree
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
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] {F : X.Modules}
variable [F.IsQuasicoherent]
variable (hF : IsCoherent F)
variable {V : X.Opens} (hV : IsAffineOpen V)

theorem P2M_GroundTheory_Arith_SchemeCoh_idealPow__reesDeg_11a749397820 (n : ℕ) (s : Γ(reesSheaf I F, reesPr I X ⁻¹ᵁ V)) :
    (idealPowι I F n).app V (reesDeg I hF hV n s) = reesCoef I hF hV n s := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«idealPowι_reesDeg» := P2M_GroundTheory_Arith_SchemeCoh_idealPow__reesDeg_11a749397820
