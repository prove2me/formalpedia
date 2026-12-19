-- Prove2me | Theorems.hex_e6.hex_3f.Thm_CVQKD_Discrete_exact_preparation
-- name    : CVQKD.Discrete.exact_preparation
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:42:52.473268+00:00
-- url     : https://prove2.me/theorems/e63f3cd8-3b61-5e5b-bc37-58527e74a226
-- title:
--   exact preparation (Discrete.Protocol.Preparation)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Preparation` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.exact_preparation`) establishes the formalized property **exact preparation** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   Module context: Exact finite source representation. Only Alice's virtual input is number-limited. Each signal vector lives in the full one-mode space.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 5 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.exact_preparation` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.exact_preparation (i : Fin m) : combine (samplingMap C K) (virtualRow C K) i = physicalRow C i`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Preparation.lean#L94-L103

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_4b.hex_8e.Def_CVQKD_Discrete_Recovery_Physical
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

noncomputable section
/-! Exact finite source representation. Only Alice's virtual input is
number-limited. Each signal vector lives in the full one-mode space. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
variable (C : Constellation m) (K : Mixing m)

theorem CVQKD.Discrete.exact_preparation (i : Fin m) :
    combine (samplingMap C K) (virtualRow C K) i = physicalRow C i := by sorry
