-- Prove2me | Theorems.hex_fa.hex_b6.Thm_GlobalTheory_T_exists_algHom_lift_residuePoint_finite_flat
-- name    : GlobalTheory.T.exists_algHom_lift_residuePoint_finite_flat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:23:00.841332+00:00
-- url     : https://prove2.me/theorems/fab6b804-a263-55b8-9aab-e767a7173df8
-- title:
--   T: exists alg Hom lift residue Point finite flat
-- statement:
--   The T construction uses the exists alg Hom lift residue Point finite flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgHomLiftResiduePointFiniteFlatStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgHomLiftResiduePointFiniteFlatStatement.lean#L6-L7

import Mathlib
import Definitions.hex_50.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomLiftResiduePointFiniteFlat
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_ff.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomLiftResiduePointFiniteFlatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_algHom_lift_residuePoint_finite_flat : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O] [IsLocalRing O], v.Integers O → ∀ (A : Type) [CommRing A] [Algebra O A] [Module.Finite O A] [Module.Flat O A] (c : A →ₐ[O] IsLocalRing.ResidueField O), ∃ x : A →ₐ[O] O, ∀ a, IsLocalRing.residue O (x a) = c a := by sorry
