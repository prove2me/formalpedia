-- Prove2me | Theorems.hex_e9.hex_0c.Thm_GlobalTheory_FullRankCoinv_exists_fibre_piece
-- name    : GlobalTheory.FullRankCoinv.exists_fibre_piece
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:54:44.093559+00:00
-- url     : https://prove2.me/theorems/e90c0901-eb89-5fc7-9293-f24ad8d3a0dd
-- title:
--   Full Rank Coinv: exists fibre piece
-- statement:
--   The Full Rank Coinv construction uses the exists fibre piece property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankExtensionIntegralExists.lean#L110-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankExtensionIntegralExists.lean#L110-L171

import Mathlib
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenRankGe
import Definitions.hex_99.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatPartitionOfUnity
import Definitions.hex_4b.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsBicharPairing
import Definitions.hex_8b.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankExtensionIntegralExists
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv MeasureTheory
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.FullRankCoinv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.FullRankCoinv.exists_fibre_piece {ρ e d : ℕ} [MeasurableSpace (Matrix (Fin e) (Fin d) k)]
    [BorelSpace (Matrix (Fin e) (Fin d) k)] (μ : Measure (Matrix (Fin e) (Fin d) k)) [μ.IsAddHaarMeasure]
    {U : Set (Matrix (Fin ρ) (Fin d) k)} {V : Set (Matrix (Fin e) (Fin d) k)}
    (hVo : IsOpen V) (hVcl : IsClosed V) (hVc : IsCompact V) (hVne : V.Nonempty)
    (hUV : ∀ Y ∈ U, ∀ Z ∈ V, ρ + e ≤ ((Matrix.fromRows Y Z).submatrix finSumFinEquiv.symm id).rank)
    {g : Matrix (Fin ρ) (Fin d) k → ℂ} (hg : g ∈ SB (Matrix (Fin ρ) (Fin d) k)) (hgU : ∀ Y, g Y ≠ 0 → Y ∈ U) :
    ∃ Θ ∈ fullRk k (ρ + e) d,
      (∀ Y₁, Integrable (fun Y₂ => Θ ((Matrix.fromRows Y₁ Y₂).submatrix finSumFinEquiv.symm id)) μ) ∧
      ∀ Y₁, ∫ Y₂, Θ ((Matrix.fromRows Y₁ Y₂).submatrix finSumFinEquiv.symm id) ∂μ = g Y₁ := by sorry
