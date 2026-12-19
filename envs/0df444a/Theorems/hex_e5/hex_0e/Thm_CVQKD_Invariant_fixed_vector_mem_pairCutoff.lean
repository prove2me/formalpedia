-- Prove2me | Theorems.hex_e5.hex_0e.Thm_CVQKD_Invariant_fixed_vector_mem_pairCutoff
-- name    : CVQKD.Invariant.fixed_vector_mem_pairCutoff
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:54.17628+00:00
-- url     : https://prove2.me/theorems/e50ed8b6-8110-5996-8722-30fa7cded210
-- title:
--   fixed vector mem pair Cutoff (Invariant.Identification)
-- statement:
--   In the `CVQKD.Invariant.Identification` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Invariant.fixed_vector_mem_pairCutoff`) establishes the following result: Every invariant vector in the actual total photon cutoff is in the actual pair cutoff.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 4, importing 6 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Invariant.fixed_vector_mem_pairCutoff` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Invariant.fixed_vector_mem_pairCutoff (n : ℕ) (hn : 2 ≤ n) (K : ℕ) (x : PhysicalSpace n) (hfixed : ∀ U : ModeUnitary n, passiveAction n U x = x) (hcut : physicalPhotonCutoff n (2 * K) x = x) : x ∈ pairCutoff n K`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/Identification.lean#L68-L92

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_0e.hex_04.Def_CVQKD_Invariant_DiagonalWeights
import Definitions.hex_89.hex_c8.Def_CVQKD_Invariant_PolynomialGeneration
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial

theorem CVQKD.Invariant.fixed_vector_mem_pairCutoff (n : ℕ) (hn : 2 ≤ n) (K : ℕ) (x : PhysicalSpace n)
    (hfixed : ∀ U : ModeUnitary n, passiveAction n U x = x)
    (hcut : physicalPhotonCutoff n (2 * K) x = x) : x ∈ pairCutoff n K := by sorry
