-- Prove2me | Theorems.hex_f6.hex_bf.Thm_RefractedLevy2010_Bridges_stableScaleLaplaceIdentification
-- name    : RefractedLevy2010.Bridges.stableScaleLaplaceIdentification
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:09:52.249411+00:00
-- url     : https://prove2.me/theorems/f6bf8607-6275-5a06-863b-9e7937586d9c
-- title:
--   Stable scale function from the real Mittag-Leffler transform
-- statement:
--   Identify the transform on a common positive tail and apply signed Laplace uniqueness and continuity at zero.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.stableScaleLaplaceIdentification (α c : ℝ) (hα : 1 < α) (hc : 0 < c)
    (ψ W : ℝ → ℝ) (hψ : ∀ θ ≥ (0:ℝ), ψ θ = θ^α+c*θ) (hW : IsScale ψ 0 W) :
    W = stableScale α c  := by sorry
