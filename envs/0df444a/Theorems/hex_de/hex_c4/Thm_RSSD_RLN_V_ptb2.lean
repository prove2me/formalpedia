-- Prove2me | Theorems.hex_de.hex_c4.Thm_RSSD_RLN_V_ptb2
-- name    : RSSD.RLN.V_ptb2
-- status  : Open
-- author  : @もち
-- created : 2026-12-13T13:13:53.637732+00:00
-- url     : https://prove2.me/theorems/dec4f6ce-9635-581d-a307-e706a0b4c2ee
-- title:
--   Step RLN.V_ptb2 in the proof of dirichlet_unique_upper
-- statement:
--   kernel bound for `V` and `∇V` at points at height `≥ δ` above `Γ` and below `L`
--
--   Intermediate lemma in the proof of uniqueness for the Dirichlet problem for the Helmholtz equation above a rough surface, with hypotheses and conclusion exactly as in the Lean statement `V_ptb2 (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hd : Differentiable ℝ f) (B : ℝ) (hB : ∀ t, |deriv f t| ≤ B) (lo hi c0 : ℝ) (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (δ L : ℝ) (hδ : 0 < δ) : ∃ CK, 0 ≤ CK ∧ ∀ (c : ℝ → ℂ), AEStronglyMeasurable c volume → ∀ Mc, (∀ s, ‖c s‖ ≤ Mc) → ∀ x : R2, δ ≤ x 1 - f (x 0) → x 1 ≤ L → ‖V k c0 f c x‖ ≤ CK * ∫ s, RLG.kp (x 0 - s) * ‖c s‖ ∧ ∀ e : R2, ‖fderiv ℝ (V k c0 f c) x e‖ ≤ CK * ‖e‖ * ∫ s, RLG.kp (x 0 - s) * ‖c s‖ `. All objects are those of the module RSSD_core and RoughSurfaceScattering.
-- source:
--   Internal decomposition of the proof of dirichlet_unique_upper (after Chandler-Wilde and Zhang, SIAM J. Appl. Math. 58 (1998)).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Definitions.hex_6d.hex_71.Def_RSSD_core

namespace RSSD




































section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLN



theorem V_ptb2 (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hd : Differentiable ℝ f) (B : ℝ)
    (hB : ∀ t, |deriv f t| ≤ B) (lo hi c0 : ℝ)
    (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (δ L : ℝ) (hδ : 0 < δ) :
    ∃ CK, 0 ≤ CK ∧ ∀ (c : ℝ → ℂ), AEStronglyMeasurable c volume → ∀ Mc, (∀ s, ‖c s‖ ≤ Mc) →
      ∀ x : R2, δ ≤ x 1 - f (x 0) → x 1 ≤ L →
      ‖V k c0 f c x‖ ≤ CK * ∫ s, RLG.kp (x 0 - s) * ‖c s‖ ∧
      ∀ e : R2, ‖fderiv ℝ (V k c0 f c) x e‖ ≤ CK * ‖e‖ * ∫ s, RLG.kp (x 0 - s) * ‖c s‖ := by sorry







end RLN

end







end RSSD
