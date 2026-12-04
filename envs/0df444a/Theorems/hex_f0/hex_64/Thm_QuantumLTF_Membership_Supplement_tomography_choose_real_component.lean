-- Prove2me | Theorems.hex_f0.hex_64.Thm_QuantumLTF_Membership_Supplement_tomography_choose_real_component
-- name    : QuantumLTF.Membership.Supplement.tomography_choose_real_component
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T17:35:48.003604+00:00
-- url     : https://prove2.me/theorems/f064f4b8-3810-502b-8e71-4dad299e8132
-- title:
--   A real direction from the larger component of a phase-ambiguous estimate
-- statement:
--   Suppose the real and imaginary parts x and y of an estimate are each within δ≤1/12 of the respective components αw and βw of a unit real direction w times a unit complex phase. The larger-norm component is nonzero and is within 4δ of w after normalization and a possible sign flip. The branch can be selected by comparing squared norms of fixed-point coordinates.
-- source:
--   Supporting lemma for Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorems 5.6 and 5.8, real-direction recovery before the three-example orientation step.

import Mathlib

set_option autoImplicit false

theorem QuantumLTF.Membership.Supplement.tomography_choose_real_component {n : ℕ}
    (w x y : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1)
    (α β δ : ℝ) (hphase : α^2 + β^2 = 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/12)
    (hx : ‖x - α • w‖ ≤ δ) (hy : ‖y - β • w‖ ≤ δ) :
    let r := if ‖y‖ ≤ ‖x‖ then x else y
    r ≠ 0 ∧ ∃ flip : Bool,
      ‖(if flip then -NormedSpace.normalize r else NormedSpace.normalize r) - w‖ ≤ 4*δ := by sorry
