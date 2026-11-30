-- Prove2me | Theorems.hex_f7.hex_07.Thm_GlobalTheory_GeomBijIso_surjective_of_geomPts
-- name    : GlobalTheory.GeomBijIso.surjective_of_geomPts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:37:20.3878+00:00
-- url     : https://prove2.me/theorems/f707cbb6-386b-462f-8980-1e1d53c6274c
-- title:
--   Geom Bij Iso: surjective of geom Pts
-- statement:
--   The Geom Bij Iso construction uses the surjective of geom Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenIsoOfBijectiveGeom.lean#L61-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenIsoOfBijectiveGeom.lean#L61-L72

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

theorem GlobalTheory.GeomBijIso.surjective_of_geomPts {X T : Scheme.{0}} (f : X ⟶ T)
    (hb : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ T),
      ∃! x : Spec (.of Ω) ⟶ X, x ≫ f = t) : Function.Surjective f := by sorry
