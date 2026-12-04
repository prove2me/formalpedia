-- Prove2me | Theorems.hex_fa.hex_77.Thm_P2M_GroundTheory_Arith_SchemeCoh_surjective_quotPow__app_5df44955eae8
-- name    : P2M_GroundTheory_Arith_SchemeCoh_surjective_quotPow__app_5df44955eae8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:40.584346+00:00
-- url     : https://prove2.me/theorems/fa77a890-1c5b-5abb-aab0-17e52670ee64
-- title:
--   P2 M Ground Theory Arith Scheme Coh surjective quot Pow  app 5df44955eae8: P2 M Ground Theory Arith Scheme Coh surjective quot Pow  app 5df44955eae8
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh surjective quot Pow  app 5df44955eae8 construction uses the P2 M Ground Theory Arith Scheme Coh surjective quot Pow  app 5df44955eae8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalIdeal.lean#L201-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalIdeal.lean#L201-L203

import Mathlib
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_60.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdeal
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
variable {X : Scheme.{u}}
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [X.Over (Spec (.of A))]
attribute [local instance] algebraOfOver
variable (I : Ideal A) (F : X.Modules)
variable [F.IsQuasicoherent]

theorem P2M_GroundTheory_Arith_SchemeCoh_surjective_quotPow__app_5df44955eae8 {V : X.Opens} (hV : IsAffineOpen V) (n : ℕ) :
    Function.Surjective ((quotPowπ I F n).app V) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«surjective_quotPowπ_app» := P2M_GroundTheory_Arith_SchemeCoh_surjective_quotPow__app_5df44955eae8
