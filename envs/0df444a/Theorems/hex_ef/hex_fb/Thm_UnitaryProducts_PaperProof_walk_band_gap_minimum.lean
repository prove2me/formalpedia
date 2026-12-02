-- Prove2me | Theorems.hex_ef.hex_fb.Thm_UnitaryProducts_PaperProof_walk_band_gap_minimum
-- name    : UnitaryProducts.PaperProof.walk_band_gap_minimum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:51:26.941754+00:00
-- url     : https://prove2.me/theorems/effb49e8-298f-5fdb-90dd-b7a8a9ac6a94
-- title:
--   Paper Proof: walk band gap minimum
-- statement:
--   The least continuous circular gap on `[0,1]` is positive and bounds every
--   pointwise gap. Compactness supplies an attained minimum.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorWalkLeakage.lean#L64-L79
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorWalkLeakage.lean#L64-L79

module
public import Definitions.hex_8f.hex_b6.Def_UnitaryProducts_PaperProof_LemWalkBands
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_9e.hex_ab.Def_UnitaryProducts_PaperProof_WalkBandProjector
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_f7.hex_de.Def_UnitaryProducts_PaperProof_CorWalkLeakage
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1
omit [NeZero d]

theorem UnitaryProducts.PaperProof.walk_band_gap_minimum (W : ℝ → 𝕄) (α β : ℝ → ℝ)
    (hband : circularBand W α β) (hu : (walk W 1).1)
    (hgc : ContinuousOn (fun s ↦ spectralWindowGap true (W s) (α s) (β s)) K) :
    let ϑ := sInf ((fun s ↦ spectralWindowGap true (W s) (α s) (β s)) '' K)
    0 < ϑ ∧ ∀ s ∈ K, ϑ ≤ spectralWindowGap true (W s) (α s) (β s) := by sorry
