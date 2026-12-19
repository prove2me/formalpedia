-- Prove2me | Theorems.hex_e6.hex_17.Thm_CVQKD_Discrete_closed_integrated_branch
-- name    : CVQKD.Discrete.closed_integrated_branch
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:44:35.208062+00:00
-- url     : https://prove2.me/theorems/e6172033-9ca6-5f39-be8b-16d5cc4c4404
-- title:
--   closed integrated branch (Discrete.Protocol.Boundary)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Boundary` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.closed_integrated_branch`) establishes the formalized property **closed integrated branch** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   Module context: A zero Alice coefficient allows a Bob-only energy test. Its weight factors out of the existing unweighted frame estimate at each fixed Bob record.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 11, importing 10 definition bundles and 5 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.closed_integrated_branch` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.closed_integrated_branch (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (ha : T.a ^ 2 ≤ T.h) (L : Levels m →L[ℂ] Levels m) (hL : T.DiskBound s L) (U : ModeUnitary n) (ψ : Joint n H) (R : H →L[ℂ] H) : (∫⁻ y, branchDensity T L U ψ R y) ≤ ENNReal.ofReal (Real.exp (T.exponent s)) * ∫⁻ z, upperDensity s T.h T.a ψ R z ∂volume.prod volume`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Boundary.lean#L77-L84

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! A zero Alice coefficient allows a Bob-only energy test. Its weight factors
out of the existing unweighted frame estimate at each fixed Bob record. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution
variable {n m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

theorem CVQKD.Discrete.closed_integrated_branch (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (ha : T.a ^ 2 ≤ T.h)
    (L : Levels m →L[ℂ] Levels m) (hL : T.DiskBound s L)
    (U : ModeUnitary n) (ψ : Joint n H) (R : H →L[ℂ] H) :
    (∫⁻ y, branchDensity T L U ψ R y) ≤ ENNReal.ofReal (Real.exp (T.exponent s)) *
      ∫⁻ z, upperDensity s T.h T.a ψ R z ∂volume.prod volume := by sorry
