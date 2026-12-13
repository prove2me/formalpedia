-- Prove2me | Theorems.hex_de.hex_f0.Thm_RSSD_RLN_V_helm2
-- name    : RSSD.RLN.V_helm2
-- status  : Open
-- author  : @もち
-- created : 2026-12-13T13:13:54.020356+00:00
-- url     : https://prove2.me/theorems/def074d0-82f0-5eb0-9713-22c45eb679a7
-- title:
--   Step RLN.V_helm2 in the proof of dirichlet_unique_upper
-- statement:
--   Intermediate lemma in the proof of uniqueness for the Dirichlet problem for the Helmholtz equation above a rough surface, with hypotheses and conclusion exactly as in the Lean statement `V_helm2 : IsHelmholtzOn (Dplus f) k (V k c0 f c) `. All objects are those of the module RSSD_core and RoughSurfaceScattering.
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










section VD
variable (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hd : Differentiable ℝ f) (B : ℝ)
  (hB : ∀ t, |deriv f t| ≤ B) (lo hi c0 : ℝ)
  (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo)
  (c : ℝ → ℂ) (hc : AEStronglyMeasurable c volume) (Mc : ℝ) (hMc : ∀ s, ‖c s‖ ≤ Mc)


include hk hd hB hlo hhi hc0 hc hMc in
theorem V_helm2 : IsHelmholtzOn (Dplus f) k (V k c0 f c) := by sorry

end VD


end RLN

end








end RSSD
