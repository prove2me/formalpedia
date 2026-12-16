-- Prove2me | Theorems.hex_f1.hex_73.Thm_GlobalTheory_PolFan_CarDim_genRank_le_of_smul_mem_span
-- name    : GlobalTheory.PolFan.CarDim.genRank_le_of_smul_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:02:28.538522+00:00
-- url     : https://prove2.me/theorems/f1733d96-2959-51af-bd96-f20f0f6c1c55
-- title:
--   Car Dim: gen Rank le of smul mem span
-- statement:
--   The Car Dim construction uses the gen Rank le of smul mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellOfQuotientCellRadicalPullback.lean#L41-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellOfQuotientCellRadicalPullback.lean#L41-L73

import Mathlib
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_07.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellOfQuotientCellRadicalPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.CarDim
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.CarDim

theorem GlobalTheory.PolFan.CarDim.genRank_le_of_smul_mem_span {X : Type} [AddCommGroup X] {m m' : ℕ} (A : Fin m' → LinearMap.BilinForm ℤ X)
    (B : Fin m → LinearMap.BilinForm ℤ X)
    (h : ∀ j, ∃ k : ℕ, 0 < k ∧ k • A j ∈ Submodule.span ℤ (Set.range B)) : genRank A ≤ genRank B := by sorry
