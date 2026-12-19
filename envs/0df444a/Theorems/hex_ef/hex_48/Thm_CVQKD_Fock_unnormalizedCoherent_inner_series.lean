-- Prove2me | Theorems.hex_ef.hex_48.Thm_CVQKD_Fock_unnormalizedCoherent_inner_series
-- name    : CVQKD.Fock.unnormalizedCoherent_inner_series
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:21.240559+00:00
-- url     : https://prove2.me/theorems/ef48692c-e2ed-5508-b8bc-c44c5dd1fe01
-- title:
--   unnormalized Coherent inner series (Fock.Coherent)
-- statement:
--   In the `CVQKD.Fock.Coherent` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Fock.unnormalizedCoherent_inner_series`) establishes the following result: Actual sector overlaps sum to the full physical inner product.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 8 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Fock.unnormalizedCoherent_inner_series` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Fock.unnormalizedCoherent_inner_series (n : ℕ) (hn : 0 < n) (A B : ParameterMatrix) (hA : (1 - A * A.conjTranspose).PosDef) (hB : (1 - B * B.conjTranspose).PosDef) : inner ℂ (unnormalizedCoherent n A) (unnormalizedCoherent n B) = ∑' k, inner ℂ (coherentSector n k A) (coherentSector n k B)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/Coherent.lean#L186-L199

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_ce.hex_d6.Def_CVQKD_Fock_FiniteKernel
import Definitions.hex_e8.hex_5c.Def_CVQKD_Fock_KernelEvaluation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail

noncomputable section
/-! Actual analytic coherent-vector assembly in physical occupation coordinates.
The finite-sector kernel is imported as a checked theorem. All convergence and
normalization inputs are derived from the actual matrix-ball domain. -/
open scoped BigOperators ComplexOrder Topology
open Matrix Filter
open CVQKD
open CVQKD.Fock
open CVQKD.FockKernelSeries

theorem CVQKD.Fock.unnormalizedCoherent_inner_series (n : ℕ) (hn : 0 < n)
    (A B : ParameterMatrix) (hA : (1 - A * A.conjTranspose).PosDef)
    (hB : (1 - B * B.conjTranspose).PosDef) :
    inner ℂ (unnormalizedCoherent n A) (unnormalizedCoherent n B) =
      ∑' k, inner ℂ (coherentSector n k A) (coherentSector n k B) := by sorry
