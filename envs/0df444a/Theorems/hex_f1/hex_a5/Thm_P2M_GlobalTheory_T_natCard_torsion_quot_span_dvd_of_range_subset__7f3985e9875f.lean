-- Prove2me | Theorems.hex_f1.hex_a5.Thm_P2M_GlobalTheory_T_natCard_torsion_quot_span_dvd_of_range_subset__7f3985e9875f
-- name    : P2M_GlobalTheory_T_natCard_torsion_quot_span_dvd_of_range_subset__7f3985e9875f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:54:35.445601+00:00
-- url     : https://prove2.me/theorems/f1a57801-a580-5b78-a917-239d1ef4caa0
-- title:
--   P2 M Global Theory T nat Card torsion quot span dvd of range subset  7f3985e9875f: P2 M Global Theory T nat Card torsion quot span dvd of range subset  7f3985e9875f
-- statement:
--   The P2 M Global Theory T nat Card torsion quot span dvd of range subset  7f3985e9875f construction uses the P2 M Global Theory T nat Card torsion quot span dvd of range subset  7f3985e9875f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NatCardTorsionQuotSpanDvdOfRangeSubsetStatement.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NatCardTorsionQuotSpanDvdOfRangeSubsetStatement.lean#L10-L14

import Mathlib
import Definitions.hex_2b.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCardTorsionQuotSpanDvdOfRangeSubset
import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAdmissibleFanOfCellMultOneCMField
import Definitions.hex_db.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCardTorsionQuotSpanDvdOfRangeSubsetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_natCard_torsion_quot_span_dvd_of_range_subset__7f3985e9875f : ∀ (L : Type) [AddCommGroup L] {m n : ℕ} (δ : Fin m → L) (γ : Fin n → L), LinearIndependent ℤ δ →
    Set.range γ ⊆ Set.range δ →
    Nat.card (Submodule.torsion ℤ (L ⧸ Submodule.span ℤ (Set.range γ))) ∣
      Nat.card (Submodule.torsion ℤ (L ⧸ Submodule.span ℤ (Set.range δ))) := by sorry

alias «GlobalTheory».«T».«natCard_torsion_quot_span_dvd_of_range_subset'» := P2M_GlobalTheory_T_natCard_torsion_quot_span_dvd_of_range_subset__7f3985e9875f
