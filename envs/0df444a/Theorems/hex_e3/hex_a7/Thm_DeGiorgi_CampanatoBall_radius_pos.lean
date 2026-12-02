-- Prove2me | Theorems.hex_e3.hex_a7.Thm_DeGiorgi_CampanatoBall_radius_pos
-- name    : DeGiorgi.CampanatoBall.radius_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:27:14.732547+00:00
-- url     : https://prove2.me/theorems/e3a726c8-0d1a-560d-917b-35709524ac17
-- title:
--   Campanato Ball: radius pos
-- statement:
--   The Campanato Ball construction uses the radius pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L33-L33
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L33-L33

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.CampanatoBall

theorem DeGiorgi.CampanatoBall.radius_pos {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) : 0 < b.radius := by sorry
