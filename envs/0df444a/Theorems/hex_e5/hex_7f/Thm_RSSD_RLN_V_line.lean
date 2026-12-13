-- Prove2me | Theorems.hex_e5.hex_7f.Thm_RSSD_RLN_V_line
-- name    : RSSD.RLN.V_line
-- status  : Open
-- author  : @もち
-- created : 2026-12-13T13:13:53.620818+00:00
-- url     : https://prove2.me/theorems/e57fc98d-16e5-5872-a0ec-17ce9b679edf
-- title:
--   Step RLN.V_line in the proof of dirichlet_unique_upper
-- statement:
--   Intermediate lemma in the proof of uniqueness for the Dirichlet problem for the Helmholtz equation above a rough surface, with hypotheses and conclusion exactly as in the Lean statement `V_line (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) (lo hi c0 H : ℝ) (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (ha : hi < H) (A : ℝ) (hA : 0 ≤ A) (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ) (hM : ∀ s, ‖φ s‖ ≤ M) : ∃ D, 0 ≤ D ∧ ∀ t : ℝ, ‖V k c0 f ((Icc (-A) A).indicator φ) (pt t H)‖ ≤ D * (1 + |t|) ^ (-(3/2:ℝ)) ∧ (∀ e : R2, ‖e‖ ≤ 1 → ‖fderiv ℝ (V k c0 f ((Icc (-A) A).indicator φ)) (pt t H) e‖ ≤ D * (1 + |t|) ^ (-(3/2:ℝ))) `. All objects are those of the module RSSD_core and RoughSurfaceScattering.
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

attribute [local instance] instNACG_CLM2n3







theorem V_line (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) (lo hi c0 H : ℝ)
    (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (ha : hi < H)
    (A : ℝ) (hA : 0 ≤ A) (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ)
    (hM : ∀ s, ‖φ s‖ ≤ M) :
    ∃ D, 0 ≤ D ∧ ∀ t : ℝ,
      ‖V k c0 f ((Icc (-A) A).indicator φ) (pt t H)‖ ≤ D * (1 + |t|) ^ (-(3/2:ℝ)) ∧
      (∀ e : R2, ‖e‖ ≤ 1 → ‖fderiv ℝ (V k c0 f ((Icc (-A) A).indicator φ)) (pt t H) e‖ ≤
        D * (1 + |t|) ^ (-(3/2:ℝ))) := by sorry


end RLN

end













end RSSD
