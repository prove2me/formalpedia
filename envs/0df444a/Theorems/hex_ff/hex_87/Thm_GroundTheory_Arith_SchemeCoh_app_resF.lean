-- Prove2me | Theorems.hex_ff.hex_87.Thm_GroundTheory_Arith_SchemeCoh_app_resF
-- name    : GroundTheory.Arith.SchemeCoh.app_resF
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:38:38.685737+00:00
-- url     : https://prove2.me/theorems/ff87608a-8806-5ab0-99d6-54d611b46a29
-- title:
--   Scheme Coh: app res F
-- statement:
--   The Scheme Coh construction uses the app res F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesNatural.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesNatural.lean#L69-L72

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

theorem GroundTheory.Arith.SchemeCoh.app_resF {M N : X.Modules} (φ : M ⟶ N) {U U' : X.Opens} (h : U' ≤ U) (y : Γ(M, U)) :
    φ.app U' (resF M h y) = resF N h (φ.app U y) := by sorry
