-- Prove2me | Theorems.hex_e5.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_reesRingHom_res
-- name    : GroundTheory.Arith.SchemeCoh.reesRingHom_res
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:38:38.240951+00:00
-- url     : https://prove2.me/theorems/e58ca2d7-a858-5035-ae84-a69dc4d44200
-- title:
--   Scheme Coh: rees Ring Hom res
-- statement:
--   The Scheme Coh construction uses the rees Ring Hom res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesNatural.lean#L37-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesNatural.lean#L37-L56

import Mathlib
import Definitions.hex_a3.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheaf
import Definitions.hex_48.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesNatural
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
  {F : X.Modules} {V V' : X.Opens} (hle : V' ≤ V)

theorem GroundTheory.Arith.SchemeCoh.reesRingHom_res (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
    (s : Γ(reesScheme I X, reesPr I X ⁻¹ᵁ V)) :
    reesRingHom hV' (resS I hle s) = (reesRingHom hV s).map (resO hle) := by sorry
