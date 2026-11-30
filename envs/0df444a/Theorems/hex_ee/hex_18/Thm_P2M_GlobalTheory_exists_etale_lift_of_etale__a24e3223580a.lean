-- Prove2me | Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
-- name    : P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:12:28.845216+00:00
-- url     : https://prove2.me/theorems/ee1899a5-f986-495c-acc0-e2e7e862687c
-- title:
--   P2 M Global Theory exists etale lift of etale  a24e3223580a: P2 M Global Theory exists etale lift of etale  a24e3223580a
-- statement:
--   The P2 M Global Theory exists etale lift of etale  a24e3223580a construction uses the P2 M Global Theory exists etale lift of etale  a24e3223580a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsEquivalenceFiniteEtaleBaseChangeResidueField.lean#L170-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsEquivalenceFiniteEtaleBaseChangeResidueField.lean#L170-L187

import Mathlib
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open IsLocalRing Polynomial TensorProduct

theorem P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a.{u, v} (R : Type u) (E : Type v) [CommRing R] [IsLocalRing R]
    [CommRing E] [Algebra (ResidueField R) E] [Algebra.Etale (ResidueField R) E] :
    ∃ (A : Type (max u v)) (_ : CommRing A) (_ : Algebra R A), Module.Finite R A ∧
      Algebra.Etale R A ∧ Nonempty (ResidueField R ⊗[R] A ≃ₐ[ResidueField R] E) := by sorry

alias «GlobalTheory».«exists_etale_lift_of_etale».«» := P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
