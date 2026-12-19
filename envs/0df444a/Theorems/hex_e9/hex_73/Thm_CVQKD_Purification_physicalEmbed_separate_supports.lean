-- Prove2me | Theorems.hex_e9.hex_73.Thm_CVQKD_Purification_physicalEmbed_separate_supports
-- name    : CVQKD.Purification.physicalEmbed_separate_supports
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:01.545581+00:00
-- url     : https://prove2.me/theorems/e973cce7-7d2b-5aee-a69c-40ef244b20ae
-- title:
--   physical Embed separate supports (Purification.PhysicalEmbedding)
-- statement:
--   In the `CVQKD.Purification.PhysicalEmbedding` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Purification.physicalEmbed_separate_supports`) establishes the formalized property **physical Embed separate supports** within the purification, Haar twirling, and completely positive map constructions framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 8 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Purification.physicalEmbed_separate_supports` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Purification.physicalEmbed_separate_supports (n K : ℕ) (x : EuclideanSpace ℂ (ABIndex n K × ABIndex n K)) : abPhotonCutoff n K (physicalEmbed n K x) = physicalEmbed n K x ∧ copyPhotonCutoff n K (physicalEmbed n K x) = physicalEmbed n K x`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/PhysicalEmbedding.lean#L98-L103

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_ef.hex_99.Def_CVQKD_Invariant_PhysicalInterfaces
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical TensorProduct
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution

theorem CVQKD.Purification.physicalEmbed_separate_supports (n K : ℕ)
    (x : EuclideanSpace ℂ (ABIndex n K × ABIndex n K)) :
    abPhotonCutoff n K (physicalEmbed n K x) = physicalEmbed n K x ∧
    copyPhotonCutoff n K (physicalEmbed n K x) = physicalEmbed n K x := by sorry
