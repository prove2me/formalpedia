-- Prove2me | Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
-- name    : P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:12:37.037914+00:00
-- url     : https://prove2.me/theorems/e9d1fc9d-33af-4a91-b2c5-50180d23fd22
-- title:
--   P2 M Global Theory flat span Base Change inf subspace  a8d93c9fa254: P2 M Global Theory flat span Base Change inf subspace  a8d93c9fa254
-- statement:
--   The P2 M Global Theory flat span Base Change inf subspace  a8d93c9fa254 construction uses the P2 M Global Theory flat span Base Change inf subspace  a8d93c9fa254 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/MapSpanBaseChangeEquivSubmoduleOf.lean#L238-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/MapSpanBaseChangeEquivSubmoduleOf.lean#L238-L254

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory

theorem P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254.{u, v} {R : Type*} (K S : Type*) (L : Type u)
    [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Field K] [Field L]
    [Algebra R S] [FaithfulSMul R S] [Module.Flat R S]
    [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L]
    {V : Type v} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
    (M : Submodule R V) (W : Submodule K V) :
    spanBaseChange K S L (M ⊓ W.restrictScalars R) =
        spanBaseChange K S L M ⊓ (W.baseChange L).restrictScalars S ∧
      Cardinal.lift.{v} (Module.rank S (spanBaseChange K S L M)) =
        Cardinal.lift.{max u v} (Module.rank R M) ∧
      Cardinal.lift.{v} (Module.rank L (W.baseChange L)) =
        Cardinal.lift.{max u v} (Module.rank K W) ∧
      Module.finrank S (spanBaseChange K S L M) = Module.finrank R M ∧
      Module.finrank L (W.baseChange L) = Module.finrank K W := by sorry

alias «GlobalTheory».«flat_spanBaseChange_inf_subspace».«» := P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
