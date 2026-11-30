-- Prove2me | Theorems.hex_e9.hex_36.Thm_GlobalTheory_GeomBijIso_exists_point_over
-- name    : GlobalTheory.GeomBijIso.exists_point_over
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:59:31.35348+00:00
-- url     : https://prove2.me/theorems/e9364279-5baa-40f2-8cc0-441a9fdb03e9
-- title:
--   Geom Bij Iso: exists point over
-- statement:
--   The Geom Bij Iso construction uses the exists point over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenIsoOfBijectiveGeom.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenIsoOfBijectiveGeom.lean#L14-L29

import Mathlib
import Definitions.hex_ce.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegrallyClosedInFractionFieldPowerSeries
import Definitions.hex_d7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenIsoOfBijectiveGeom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.GeomBijIso

theorem GlobalTheory.GeomBijIso.exists_point_over {K : Type} [Field K] [CharZero K] {X T : Scheme.{0}} (f : X ⟶ T)
    (q : T ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (hinj : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω],
      Function.Injective fun a : Spec (.of Ω) ⟶ X ↦ a ≫ f)
    (t : T) (x : X) (hx : f x = t) :
    ∃ x₀ : Spec (T.residueField t) ⟶ X, x₀ ≫ f = T.fromSpecResidueField t ∧ x ∈ Set.range x₀ := by sorry
