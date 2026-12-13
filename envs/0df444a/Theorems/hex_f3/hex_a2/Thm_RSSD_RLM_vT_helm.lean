-- Prove2me | Theorems.hex_f3.hex_a2.Thm_RSSD_RLM_vT_helm
-- name    : RSSD.RLM.vT_helm
-- status  : Open
-- author  : @もち
-- created : 2026-12-13T13:13:52.763331+00:00
-- url     : https://prove2.me/theorems/f3a2956d-bf7e-5a42-a2fb-d98f983046de
-- title:
--   Step RLM.vT_helm in the proof of dirichlet_unique_upper
-- statement:
--   Intermediate lemma in the proof of uniqueness for the Dirichlet problem for the Helmholtz equation above a rough surface, with hypotheses and conclusion exactly as in the Lean statement `vT_helm (k h A : ℝ) (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ) (hM : ∀ t, ‖φ t‖ ≤ M) : IsHelmholtzOn {x : R2 | h < x 1} k (vT k h A φ) `. All objects are those of the module RSSD_core and RoughSurfaceScattering.
-- source:
--   Internal decomposition of the proof of dirichlet_unique_upper (after Chandler-Wilde and Zhang, SIAM J. Appl. Math. 58 (1998)).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Definitions.hex_6d.hex_71.Def_RSSD_core

namespace RSSD







section

open MeasureTheory Filter Topology
open RoughSurfaceScattering

attribute [local instance] instNACG_CLM2R

attribute [local instance] instBS2R

namespace RLM




















lemma vT_helm (k h A : ℝ) (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ)
    (hM : ∀ t, ‖φ t‖ ≤ M) : IsHelmholtzOn {x : R2 | h < x 1} k (vT k h A φ) := by sorry



end RLM

end




































end RSSD
