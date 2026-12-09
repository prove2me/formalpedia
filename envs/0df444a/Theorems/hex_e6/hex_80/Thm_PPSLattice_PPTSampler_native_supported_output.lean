-- Prove2me | Theorems.hex_e6.hex_80.Thm_PPSLattice_PPTSampler_native_supported_output
-- name    : PPSLattice.PPTSampler.native_supported_output
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T23:19:27.001572+00:00
-- url     : https://prove2.me/theorems/e6807142-fce3-5333-9d33-7e77407d54a6
-- title:
--   Select a supported output of an exact polynomial sampler in polynomial time
-- statement:
--   Every exact finite fair-coin polynomial-time sampler has a deterministic polynomial-time selector in the same machine model, choosing one supported output on each encoded input.
-- source:
--   Exact finite-coin PPSLattice.PPTSampler interface. Polynomial selector used for compactness of Construction 4.6, https://prove2.me/theorems/2bc496c7-4311-5ed6-8c51-03f4475517d8.

import Definitions.hex_61.hex_0e.Def_PPSLattice_PPTSampler
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
open PPSLattice QAlgorithms.Complexity OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

theorem PPSLattice.PPTSampler.native_supported_output {ι : Type} {code : ι → Str} {law : ι → PMF Str}
    (h : PPTSampler code law) :
    ∃ f : Str → Str, Poly f ∧ ∀ a, f (code a) ∈ (law a).support := by sorry
