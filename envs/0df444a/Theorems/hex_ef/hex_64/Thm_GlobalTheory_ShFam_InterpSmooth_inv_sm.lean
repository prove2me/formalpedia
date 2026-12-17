-- Prove2me | Theorems.hex_ef.hex_64.Thm_GlobalTheory_ShFam_InterpSmooth_inv_sm
-- name    : GlobalTheory.ShFam.InterpSmooth.inv_sm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:08:09.108571+00:00
-- url     : https://prove2.me/theorems/ef6406e6-11aa-5f56-b6d8-940e1a443a24
-- title:
--   Interp Smooth: inv sm
-- statement:
--   The Interp Smooth construction uses the inv sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenMetricSmoothOfHodge.lean#L32-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenMetricSmoothOfHodge.lean#L32-L44

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_af.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricSmoothOfHodge
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.InterpSmooth
variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {U : Set E'}
variable {n : ℕ}

theorem GlobalTheory.ShFam.InterpSmooth.inv_sm {A : E' → Matrix (Fin n) (Fin n) ℂ} (h : EntSm A U) (h0 : ∀ v ∈ U, (A v).det ≠ 0) :
    EntSm (fun v => (A v)⁻¹) U := by sorry
