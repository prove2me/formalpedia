-- Prove2me | Theorems.hex_de.hex_bd.Thm_UpperTheory_etaleLocallyHolds_of_pointwise_cover_or_affine_local
-- name    : UpperTheory.etaleLocallyHolds_of_pointwise_cover_or_affine_local
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:45:57.383858+00:00
-- url     : https://prove2.me/theorems/debd1fbe-a773-5528-86ff-cd837dee0ae5
-- title:
--   Upper Theory: etale Locally Holds of pointwise cover or affine local
-- statement:
--   The Upper Theory construction uses the etale Locally Holds of pointwise cover or affine local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleLocallyHoldsOfPointwiseCoverOrAffineLocal.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleLocallyHoldsOfPointwiseCoverOrAffineLocal.lean#L18-L31

import Mathlib
import Definitions.hex_9c.hex_22.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_LocallyExactCech
import Definitions.hex_6d.hex_6e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LocallyHoldsOfForallAndMonoAndInterAndPullback
import Definitions.hex_bf.hex_b0.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleLocallyHoldsOfPointwiseCoverOrAffineLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite UpperTheory.Et

theorem UpperTheory.etaleLocallyHolds_of_pointwise_cover_or_affine_local :
    ∀ (U : Scheme.{0}) (P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop), (∀ (V W : Scheme.{0}) (g : V ⟶ U) (k : W ⟶ V), P V g → P W (k ≫ g)) →
    ((∀ x : U, ∃ (V : Scheme.{0}) (g : V ⟶ U), Etale g ∧ x ∈ Set.range g ∧ P V g) → LocT Scheme.etaleTopology U P) ∧
    ((∀ (A : CommRingCat.{0}) (g : Spec A ⟶ U), LocT Scheme.etaleTopology (Spec A) fun V k => P V (k ≫ g)) → LocT Scheme.etaleTopology U P) := by sorry
