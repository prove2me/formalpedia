-- Prove2me | Theorems.hex_f0.hex_6f.Thm_GlobalTheory_exists_finite_flat_spec_of_quasiFinite_of_henselian
-- name    : GlobalTheory.exists_finite_flat_spec_of_quasiFinite_of_henselian
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:12:46.040478+00:00
-- url     : https://prove2.me/theorems/f06fe6a4-5861-5caa-a62f-948d92fbb451
-- title:
--   Global Theory: exists finite flat spec of quasi Finite of henselian
-- statement:
--   The Global Theory construction uses the exists finite flat spec of quasi Finite of henselian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteFlatQuasiSection.lean#L9-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteFlatQuasiSection.lean#L9-L38

import Mathlib
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Definitions.hex_0c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteFlatQuasiSection
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory

theorem GlobalTheory.exists_finite_flat_spec_of_quasiFinite_of_henselian :
    ∀ (S : Type) [CommRing S] [HenselianLocalRing S] (Y : Scheme.{0}) (f : Y ⟶ Spec (.of S))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [LocallyQuasiFinite f] [Flat f],
      (∃ y : Y, f y = IsLocalRing.closedPoint S) → ∃ (A : Type) (_ : CommRing A) (_ : Algebra S A),
        Module.Finite S A ∧ Module.Flat S A ∧ Nontrivial A ∧
          ∃ h : Spec (.of A) ⟶ Y, h ≫ f = Spec.map (CommRingCat.ofHom (algebraMap S A)) := by sorry
