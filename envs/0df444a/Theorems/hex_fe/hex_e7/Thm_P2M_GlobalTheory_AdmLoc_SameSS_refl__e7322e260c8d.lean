-- Prove2me | Theorems.hex_fe.hex_e7.Thm_P2M_GlobalTheory_AdmLoc_SameSS_refl__e7322e260c8d
-- name    : P2M_GlobalTheory_AdmLoc_SameSS_refl__e7322e260c8d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:34:45.045859+00:00
-- url     : https://prove2.me/theorems/fee7ea65-516e-5d61-ba27-4319945647a3
-- title:
--   P2 M Global Theory Adm Loc Same SS refl  e7322e260c8d: P2 M Global Theory Adm Loc Same SS refl  e7322e260c8d
-- statement:
--   The P2 M Global Theory Adm Loc Same SS refl  e7322e260c8d construction uses the P2 M Global Theory Adm Loc Same SS refl  e7322e260c8d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSeriesOfExact.lean#L181-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSeriesOfExact.lean#L181-L181

import Mathlib
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmLoc
variable {O G : Type} [CommRing O] [Group G]
variable {M M' A A' C C' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
  [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O A']
  [AddCommGroup C] [Module O C] [AddCommGroup C'] [Module O C']
variable {π : Representation O G M} {π' : Representation O G M'} {α : Representation O G A}
  {α' : Representation O G A'} {γ : Representation O G C} {γ' : Representation O G C'}

theorem P2M_GlobalTheory_AdmLoc_SameSS_refl__e7322e260c8d (h : IsFiniteLength (MonoidAlgebra O G) π.asModule) : SameSS π π := by sorry

alias «GlobalTheory».«AdmLoc».«SameSS».«refl'» := P2M_GlobalTheory_AdmLoc_SameSS_refl__e7322e260c8d
