-- Prove2me | Theorems.hex_e9.hex_c5.Thm_GlobalTheory_GenericUnitary_isComplementaryProduct_zero
-- name    : GlobalTheory.GenericUnitary.isComplementaryProduct_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:48:25.538306+00:00
-- url     : https://prove2.me/theorems/e9c519e6-6685-5f03-8aae-bd5e28354fb6
-- title:
--   Generic Unitary: is Complementary Product zero
-- statement:
--   The Generic Unitary construction uses the is Complementary Product zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsComplementaryProductAbsPow.lean#L86-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsComplementaryProductAbsPow.lean#L86-L101

import Mathlib
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_cd.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsComplementaryProductAbsPow_fc185338c5a132da
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open GlobalTheory GlobalTheory.GenericUnitary
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.GenericUnitary.isComplementaryProduct_zero {π : Representation ℂ (GL (Fin 0) k) V} (hi : π.IsIrreducible) :
    IsComplementaryProduct π := by sorry
