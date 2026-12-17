-- Prove2me | Theorems.hex_f7.hex_20.Thm_GlobalTheory_ShFam_exists_norm_le_mul_coord
-- name    : GlobalTheory.ShFam.exists_norm_le_mul_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:15:45.720826+00:00
-- url     : https://prove2.me/theorems/f720f810-cedb-563c-b278-9191026f0650
-- title:
--   Sh Fam: exists norm le mul coord
-- statement:
--   The Sh Fam construction uses the exists norm le mul coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NegLogCoordLeRadius.lean#L14-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NegLogCoordLeRadius.lean#L14-L62

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPointStatement
import Definitions.hex_c9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegLogCoordLeRadius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Topology ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam

theorem GlobalTheory.ShFam.exists_norm_le_mul_coord {n : ℕ} {G : (Fin n → ℂ) → ℂ} {W : Set (Fin n → ℂ)} (hW : IsOpen W)
    (hG : DifferentiableOn ℂ G W) {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ W) (k : Fin n)
    (hv : ∀ z ∈ W, z k = 0 → G z = 0) : ∃ L : ℝ, 0 < L ∧ ∀ᶠ z in 𝓝 z₀, ‖G z‖ ≤ L * ‖z k‖ := by sorry
