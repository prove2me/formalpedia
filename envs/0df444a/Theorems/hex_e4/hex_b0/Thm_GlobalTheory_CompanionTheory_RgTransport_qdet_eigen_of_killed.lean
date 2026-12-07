-- Prove2me | Theorems.hex_e4.hex_b0.Thm_GlobalTheory_CompanionTheory_RgTransport_qdet_eigen_of_killed
-- name    : GlobalTheory.CompanionTheory.RgTransport.qdet_eigen_of_killed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:20:18.523392+00:00
-- url     : https://prove2.me/theorems/e4b0b76f-e483-55f8-97df-a339f55544e5
-- title:
--   Rg Transport: qdet eigen of killed
-- statement:
--   The Rg Transport construction uses the qdet eigen of killed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/QuantumDeterminantBlockEigenvalue.lean#L29-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/QuantumDeterminantBlockEigenvalue.lean#L29-L68

import Mathlib
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_f3.hex_5f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantAntiHomomorphismStatement
import Definitions.hex_1e.hex_d9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CommutingLocallyNilpotentCommonKernelStatement
import Definitions.hex_d3.hex_fa.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantBlockEigenvalue
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgTransport
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL

theorem GlobalTheory.CompanionTheory.RgTransport.qdet_eigen_of_killed {n : ℕ} (Q : GMod n) (d : Fin 3 → ℕ) (h : ∑ i, d i = n) (w : Q.V)
    (hw : ∀ a b, blk (stdBlocks d h) b < blk (stdBlocks d h) a → Q.E a b w = 0)
    (c : Fin 3 → ℂ → ℂ) (hc : ∀ i Y, Qd Q d h i Y w = c i Y • w) (Y : ℂ) :
    qdet Q.E (Y + ((n : ℂ) - 1) / 2) w = (∏ i, c i Y) • w := by sorry
