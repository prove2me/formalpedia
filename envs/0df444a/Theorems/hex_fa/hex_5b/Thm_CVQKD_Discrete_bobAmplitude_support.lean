-- Prove2me | Theorems.hex_fa.hex_5b.Thm_CVQKD_Discrete_bobAmplitude_support
-- name    : CVQKD.Discrete.bobAmplitude_support
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:19:25.6393+00:00
-- url     : https://prove2.me/theorems/fa5b9707-494b-5a1a-8fe6-039838ea8e3c
-- title:
--   bob Amplitude support (Discrete.Gaussian.Disturbance)
-- statement:
--   In the `CVQKD.Discrete.Gaussian.Disturbance` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.bobAmplitude_support`) establishes the following result: Support of the normalized, conditional Gaussian amplitude follows from the actual subnormalized Bob density averaged over ordinary volume.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 8 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.bobAmplitude_support` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.bobAmplitude_support {I : Type*} [Countable I] (u : I → CanonicalCopy n) : ∀ᵐ y ∂volume, ∀ i, (R • operator (eveMarginal n Λ)) (u i) = 0 → ∀ v, inner ℂ (u i) (bobAmplitude n Λ y v) = 0`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Gaussian/Disturbance.lean#L16-L50

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {n : ℕ} {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
  (hn : 0 < n) {R : ℝ} (hR : 0 < R)
include hΛ hn hR

theorem CVQKD.Discrete.bobAmplitude_support {I : Type*} [Countable I] (u : I → CanonicalCopy n) :
    ∀ᵐ y ∂volume, ∀ i, (R • operator (eveMarginal n Λ)) (u i) = 0 →
      ∀ v, inner ℂ (u i) (bobAmplitude n Λ y v) = 0 := by sorry
