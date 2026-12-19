-- Prove2me | Theorems.hex_e0.hex_79.Thm_CVQKD_Components_occupationEntry_hasSum
-- name    : CVQKD.Components.occupationEntry_hasSum
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:24.195287+00:00
-- url     : https://prove2.me/theorems/e079a16c-acf8-54b1-98bb-040ae1cfce2c
-- title:
--   occupation Entry has Sum (Components.FiniteColumnProducts)
-- statement:
--   In the `CVQKD.Components.FiniteColumnProducts` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.occupationEntry_hasSum`) establishes the formalized property **occupation Entry has Sum** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: Finite products of actual one-copy column series. Positive count integrals provide genuine trace-norm convergence without trace-class completeness.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 7 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.occupationEntry_hasSum` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.occupationEntry_hasSum {I M : Type*} [DecidableEq M] {v : I → Space M} {T : HermitianTC (Space M)} (hs : HasSum (fun i => rankOneHermitian (v i)) T) (a b : Occupation M) : HasSum (fun i => conj (v i b) * v i a) (operator T (occupationKet b) a)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/FiniteColumnProducts.lean#L14-L27

import Definitions.hex_ae.hex_33.Def_CVQKD_Components_FiniteColumnProducts
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation

noncomputable section
/-! Finite products of actual one-copy column series. Positive count integrals
provide genuine trace-norm convergence without trace-class completeness. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem CVQKD.Components.occupationEntry_hasSum {I M : Type*} [DecidableEq M]
    {v : I → Space M} {T : HermitianTC (Space M)}
    (hs : HasSum (fun i => rankOneHermitian (v i)) T) (a b : Occupation M) :
    HasSum (fun i => conj (v i b) * v i a) (operator T (occupationKet b) a) := by sorry
