-- Prove2me | Theorems.hex_e5.hex_62.Thm_CVQKD_Invariant_fixed_polynomial_on_chart
-- name    : CVQKD.Invariant.fixed_polynomial_on_chart
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:33.356619+00:00
-- url     : https://prove2.me/theorems/e562be13-9a77-53b9-816a-ca64db634912
-- title:
--   fixed polynomial on chart (Invariant.OrbitChart)
-- statement:
--   In the `CVQKD.Invariant.OrbitChart` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Invariant.fixed_polynomial_on_chart`) establishes the formalized property **fixed polynomial on chart** within the unitary and symplectic invariance lemmas on multi-mode bosonic spaces framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 5 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Invariant.fixed_polynomial_on_chart` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Invariant.fixed_polynomial_on_chart (n : ℕ) (hn : 2 ≤ n) (p : MvPolynomial (PhysicalModes n) ℂ) (hp : ∀ U : ModeUnitary n, linearSubstitution (passiveMatrix n U) p = p) (C D : Columns n) (ha : IsUnit (topChart n hn C)) (hM : IsUnit (C.transpose * D)) : eval (configuration n C D) p = eval (configuration n (canonicalColumns n) (canonicalColumns n * (C.transpose * D))) p`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/OrbitChart.lean#L85-L103

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_55.hex_df.Def_CVQKD_Invariant_Configurations
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_33.hex_bc.Def_CVQKD_Invariant_OrbitChart

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution Matrix MvPolynomial

theorem CVQKD.Invariant.fixed_polynomial_on_chart (n : ℕ) (hn : 2 ≤ n)
    (p : MvPolynomial (PhysicalModes n) ℂ)
    (hp : ∀ U : ModeUnitary n, linearSubstitution (passiveMatrix n U) p = p)
    (C D : Columns n) (ha : IsUnit (topChart n hn C)) (hM : IsUnit (C.transpose * D)) :
    eval (configuration n C D) p =
      eval (configuration n (canonicalColumns n) (canonicalColumns n * (C.transpose * D))) p := by sorry
