-- Prove2me | Theorems.hex_dc.hex_48.Thm_CompanionTheory_RgGu_NR_Sig_inv_smul
-- name    : CompanionTheory.RgGu.NR.Sig.inv_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:36:21.823958+00:00
-- url     : https://prove2.me/theorems/dc480435-2d52-5878-ace9-506d8c87ee9c
-- title:
--   Sig: inv smul
-- statement:
--   The Sig construction uses the inv smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/PosMkIff.lean#L265-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/PosMkIff.lean#L265-L267

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Definitions.hex_2a.hex_3f.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_PosMkIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Module
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR CompanionTheory.RgGu.NR.Sig
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
variable {I : Type} {ι : I → I} {T : I → Module.End ℂ W}
omit [FiniteDimensional ℂ W]

theorem CompanionTheory.RgGu.NR.Sig.inv_smul {B : Sq W} (h : Inv ι T B) (c : ℂ) : Inv ι T (c • B) := by sorry
