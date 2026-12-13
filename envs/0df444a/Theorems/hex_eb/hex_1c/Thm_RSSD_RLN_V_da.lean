-- Prove2me | Theorems.hex_eb.hex_1c.Thm_RSSD_RLN_V_da
-- name    : RSSD.RLN.V_da
-- status  : Open
-- author  : @もち
-- created : 2026-12-13T13:13:53.826991+00:00
-- url     : https://prove2.me/theorems/eb1ccce2-bf5e-5132-9a18-e93123861287
-- title:
--   Step RLN.V_da in the proof of dirichlet_unique_upper
-- statement:
--   Intermediate lemma in the proof of uniqueness for the Dirichlet problem for the Helmholtz equation above a rough surface, with hypotheses and conclusion exactly as in the Lean statement `V_da (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) (lo hi c0 : ℝ) (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (c : ℝ → ℂ) (hc : AEStronglyMeasurable c volume) (Mc : ℝ) (hMc : ∀ s, ‖c s‖ ≤ Mc) (x : R2) (hx : hi < x 1) : DifferentiableAt ℝ (V k c0 f c) x `. All objects are those of the module RSSD_core and RoughSurfaceScattering.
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







lemma V_da (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) (lo hi c0 : ℝ)
    (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo)
    (c : ℝ → ℂ) (hc : AEStronglyMeasurable c volume) (Mc : ℝ) (hMc : ∀ s, ‖c s‖ ≤ Mc)
    (x : R2) (hx : hi < x 1) : DifferentiableAt ℝ (V k c0 f c) x := by sorry


end RLN

end











end RSSD
