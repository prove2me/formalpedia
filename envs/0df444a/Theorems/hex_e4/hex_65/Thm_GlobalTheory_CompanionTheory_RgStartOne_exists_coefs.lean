-- Prove2me | Theorems.hex_e4.hex_65.Thm_GlobalTheory_CompanionTheory_RgStartOne_exists_coefs
-- name    : GlobalTheory.CompanionTheory.RgStartOne.exists_coefs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:14:33.545383+00:00
-- url     : https://prove2.me/theorems/e465d3be-9cb8-5a0f-9217-8ed5735558a1
-- title:
--   Rg Start One: exists coefs
-- statement:
--   The Rg Start One construction uses the exists coefs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetInitial.lean#L790-L810
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetInitial.lean#L790-L810

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_13.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PolynomialNilpotentPath
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_ab.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsEvalAtOfMem
import Definitions.hex_44.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetInitial
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgStartOne
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL GlobalTheory.CompanionTheory.RgTransport
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgStartOne.exists_coefs (X : GMod n) {A : Matrix (Fin n) (Fin n) ℂ} (B : GradBasis A) :
    ∃ a : Fin 3 → ℕ → Module.End ℂ X.V, (∀ i, a i (dims n B.j i) = 1) ∧
      (∀ i (u : ℂ), qdet (Xb X B i) u = ∑ k ∈ Finset.range (dims n B.j i + 1), u ^ k • a i k) ∧
      (∀ i, 1 ≤ dims n B.j i → a i (dims n B.j i - 1) = ∑ p, Xb X B i p p -
        ((dims n B.j i : ℂ) * ((dims n B.j i : ℂ) - 1) / 2) • 1) ∧
      ∀ i j k l, Commute (a i k) (a j l) := by sorry
