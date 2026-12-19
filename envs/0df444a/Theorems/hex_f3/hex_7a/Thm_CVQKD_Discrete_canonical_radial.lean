-- Prove2me | Theorems.hex_f3.hex_7a.Thm_CVQKD_Discrete_canonical_radial
-- name    : CVQKD.Discrete.canonical_radial
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:46:31.316846+00:00
-- url     : https://prove2.me/theorems/f37a72a7-aafe-57ee-9566-5566c78ee83e
-- title:
--   canonical radial (Discrete.Synthesis.Canonical)
-- statement:
--   In the `CVQKD.Discrete.Synthesis.Canonical` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.canonical_radial`) establishes the formalized property **canonical radial** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 15, importing 11 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.canonical_radial` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.canonical_radial (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1) (hq : 0 < q) (herr : errorBound n (K+q-1) η < 1) {ρ : Matrix (ABIndex n K) (ABIndex n K) ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace.re ≤ 1) : ∃ g : ArrayCoeff K q, RadialExpansion n η g (physicalEveEquiv n (canonicalVector n K ρ))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Synthesis/Canonical.lean#L21-L48

import Definitions.hex_4d.hex_cd.Def_CVQKD_Discrete_Protocol_Expansion
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e6.hex_b8.Def_CVQKD_Purification_CanonicalVector
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {K q : ℕ} {η : ℝ}

theorem CVQKD.Discrete.canonical_radial (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1)
    (hq : 0 < q) (herr : errorBound n (K+q-1) η < 1)
    {ρ : Matrix (ABIndex n K) (ABIndex n K) ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace.re ≤ 1) :
    ∃ g : ArrayCoeff K q, RadialExpansion n η g (physicalEveEquiv n (canonicalVector n K ρ)) := by sorry
