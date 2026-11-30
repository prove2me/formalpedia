-- Prove2me | Theorems.hex_db.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_ptNorm_resPt_eq_76a4d4b4c487
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_ptNorm_resPt_eq_76a4d4b4c487
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:20:04.613708+00:00
-- url     : https://prove2.me/theorems/dbc42407-3290-5720-9037-f5a374da4648
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup pt Norm res Pt eq 76a4d4b4c487: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup pt Norm res Pt eq 76a4d4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup pt Norm res Pt eq 76a4d4b4c487 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup pt Norm res Pt eq 76a4d4b4c487 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionImageSup.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionImageSup.lean#L37-L44

import Mathlib
import Definitions.hex_c5.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionImageSup
import Definitions.hex_e4.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartSup
import Definitions.hex_30.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionSupBound
import Definitions.hex_65.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionImageSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Set Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionImageSup
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_ptNorm_resPt_eq_76a4d4b4c487 (d : HSMDatum D Ω κ) {n : ℕ} {f : MvPolynomial (Ix κ) ℂ} (hf : f.IsHomogeneous n)
    {x y : d.R.X} (hy : y ∈ d.R.U x) :
    ptNorm d.m (RingHom.id ℂ) n f (resPt d y) = ptNorm d.m (RingHom.id ℂ) n f (d.R.lift x y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionImageSup».«ptNorm_resPt_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_ptNorm_resPt_eq_76a4d4b4c487
