-- Prove2me | Theorems.hex_fd.hex_1e.Thm_KLP2012_Bridges_refractionValuePrimitiveProfile
-- name    : KLP2012.Bridges.refractionValuePrimitiveProfile
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:58:38.078244+00:00
-- url     : https://prove2.me/theorems/fd1e5747-2d30-5600-8470-283c651fb5e5
-- title:
--   Causal primitive representation of the fitted refraction value
-- statement:
--   At a fitted strictly positive threshold, integrate the centred scale convolution by parts, using the shifted scale primitive and the positive-reserve second scale derivative.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory Set Filter KLP2012 Noba2018.Periodic
open scoped NNReal Topology
noncomputable section

theorem KLP2012.Bridges.refractionValuePrimitiveProfile (W V : ℝ → ℝ) (q δ r b : ℝ) (hb : 0<b)
    (hV0 : ∀ x<0,V x=0) (hVc : ContinuousOn V (Ici 0))
    (hWc : ContDiffOn ℝ 1 (deriv W) (Ioi 0))
    (hFit : deriv W b=hFunction V W q δ r b) (hH : hFunction V W q δ r b≠0) :
    let H := hFunction V W q δ r b
    ∀ x : ℝ, refractionValue V W q δ r b x =
      (1/H)*W x+(δ/H)*(∫ u in Ioo (0:ℝ) (x-b),deriv (deriv W) (b+u)*Wbar V (x-b-u))  := by sorry
