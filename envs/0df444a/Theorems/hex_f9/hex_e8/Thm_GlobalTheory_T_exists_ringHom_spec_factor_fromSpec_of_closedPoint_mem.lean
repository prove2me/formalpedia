-- Prove2me | Theorems.hex_f9.hex_e8.Thm_GlobalTheory_T_exists_ringHom_spec_factor_fromSpec_of_closedPoint_mem
-- name    : GlobalTheory.T.exists_ringHom_spec_factor_fromSpec_of_closedPoint_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:20:20.714487+00:00
-- url     : https://prove2.me/theorems/f9e83fbd-a175-5d62-ba6b-f6fafc368b50
-- title:
--   T: exists ring Hom spec factor from Spec of closed Point mem
-- statement:
--   The T construction uses the exists ring Hom spec factor from Spec of closed Point mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecLocalHomFactorsAffineOpenStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecLocalHomFactorsAffineOpenStatement.lean#L6-L9

import Mathlib
import Definitions.hex_f8.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecLocalHomFactorsAffineOpen
import Mathlib
import Definitions.hex_48.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecLocalHomFactorsAffineOpenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_ringHom_spec_factor_fromSpec_of_closedPoint_mem : ∀ (X : Scheme.{0}) (V : X.Opens) (hV : IsAffineOpen V) (A : Type) [CommRing A] [IsLocalRing A]
    (f : Spec (CommRingCat.of A) ⟶ X), f (IsLocalRing.closedPoint A) ∈ V →
    ∃ g : Γ(X, V) →+* A, f = Spec.map (CommRingCat.ofHom g) ≫ hV.fromSpec := by sorry
