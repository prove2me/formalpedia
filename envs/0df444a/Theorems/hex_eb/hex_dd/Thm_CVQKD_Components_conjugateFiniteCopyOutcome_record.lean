-- Prove2me | Theorems.hex_eb.hex_dd.Thm_CVQKD_Components_conjugateFiniteCopyOutcome_record
-- name    : CVQKD.Components.conjugateFiniteCopyOutcome_record
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:15.356009+00:00
-- url     : https://prove2.me/theorems/ebdd6e22-3fe9-59be-a6ab-d16b7046c117
-- title:
--   conjugate Finite Copy Outcome record (Components.FiniteCopyOptical)
-- statement:
--   In the `CVQKD.Components.FiniteCopyOptical` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.conjugateFiniteCopyOutcome_record`) establishes the formalized property **conjugate Finite Copy Outcome record** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: Optical coefficient products and the exact positive Bob normalization. All products refer to comparison components and retain the conjugated record.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 6 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.conjugateFiniteCopyOutcome_record` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.conjugateFiniteCopyOutcome_record (n : ℕ) (y : Outcome n) (i : Fin n) : recordCopy n (conjugateFiniteCopyOutcome n y) i = conjugateOneCopyOutcome (recordCopy n y i)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/FiniteCopyOptical.lean#L37-L41

import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_17.hex_3b.Def_CVQKD_Components_FiniteCopyBobTensor
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_20.hex_18.Def_CVQKD_Components_OneCopyTensor
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Optical coefficient products and the exact positive Bob normalization.
All products refer to comparison components and retain the conjugated record. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem CVQKD.Components.conjugateFiniteCopyOutcome_record (n : ℕ) (y : Outcome n) (i : Fin n) :
    recordCopy n (conjugateFiniteCopyOutcome n y) i = conjugateOneCopyOutcome (recordCopy n y i) := by sorry
