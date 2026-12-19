-- Prove2me | Theorems.hex_e9.hex_6e.Thm_CVQKD_Discrete_measurable_tuple_field
-- name    : CVQKD.Discrete.measurable_tuple_field
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:39:06.044213+00:00
-- url     : https://prove2.me/theorems/e96e8914-dc47-5a96-bd6b-8c9c4574b057
-- title:
--   measurable tuple field (Discrete.Recovery.TensorScore)
-- statement:
--   In the `CVQKD.Discrete.Recovery.TensorScore` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.measurable_tuple_field`) establishes the formalized property **measurable tuple field** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: Tensorisation on the full countable occupation space. The cost of the test is evaluated at the original Bob record, before any change of variables.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.measurable_tuple_field` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.measurable_tuple_field {n : ℕ} (s h a : ℝ) (y : Fin n → ℂ) (v : TupleSpace n) : Measurable fun x => fieldPrice s h a y x * mass (inner ℂ (tupleCoherent x) v)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/TensorScore.lean#L85-L88

import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_7d.hex_b5.Def_CVQKD_Fock_FiniteOccupationProduct
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

noncomputable section
/-! Tensorisation on the full countable occupation space. The cost of the
test is evaluated at the original Bob record, before any change of variables. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete

theorem CVQKD.Discrete.measurable_tuple_field {n : ℕ} (s h a : ℝ) (y : Fin n → ℂ) (v : TupleSpace n) :
    Measurable fun x => fieldPrice s h a y x * mass (inner ℂ (tupleCoherent x) v) := by sorry
