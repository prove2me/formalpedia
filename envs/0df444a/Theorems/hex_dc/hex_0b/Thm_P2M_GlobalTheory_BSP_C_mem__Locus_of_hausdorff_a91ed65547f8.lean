-- Prove2me | Theorems.hex_dc.hex_0b.Thm_P2M_GlobalTheory_BSP_C_mem__Locus_of_hausdorff_a91ed65547f8
-- name    : P2M_GlobalTheory_BSP_C_mem__Locus_of_hausdorff_a91ed65547f8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:21:00.497852+00:00
-- url     : https://prove2.me/theorems/dc0ba87f-66f4-5413-9f0d-68c04ad745db
-- title:
--   P2 M Global Theory BSP C mem  Locus of hausdorff a91ed65547f8: P2 M Global Theory BSP C mem  Locus of hausdorff a91ed65547f8
-- statement:
--   The P2 M Global Theory BSP C mem  Locus of hausdorff a91ed65547f8 construction uses the P2 M Global Theory BSP C mem  Locus of hausdorff a91ed65547f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CMemDeltaCommuteLocusSubringOfIsHausdorff.lean#L101-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CMemDeltaCommuteLocusSubringOfIsHausdorff.lean#L101-L126

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_71.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaAddSubMemPowStatement
import Definitions.hex_ce.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemDeltaCommuteLocusSubringOfIsHausdorff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP
open GlobalTheory.BSP.WDelta

theorem P2M_GlobalTheory_BSP_C_mem__Locus_of_hausdorff_a91ed65547f8 : ∀ (l : ℕ) [Fact l.Prime] (a : ℕ) [NeZero a] (C : Type) [CommRing C]
    (DC : Delta l C) (J : Ideal C), (l : C) ∈ J → IsHausdorff J C → ∀ σ : (Wq l a)⟦X⟧ →+* C,
    ∀ w : Wq l a, PowerSeries.C w ∈ δLocus (deltaS l a) DC σ := by sorry

alias «GlobalTheory».«BSP».«C_mem_δLocus_of_hausdorff» := P2M_GlobalTheory_BSP_C_mem__Locus_of_hausdorff_a91ed65547f8
