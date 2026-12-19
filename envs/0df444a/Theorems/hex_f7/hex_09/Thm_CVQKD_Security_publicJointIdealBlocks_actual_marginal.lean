-- Prove2me | Theorems.hex_f7.hex_09.Thm_CVQKD_Security_publicJointIdealBlocks_actual_marginal
-- name    : CVQKD.Security.publicJointIdealBlocks_actual_marginal
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:45.886044+00:00
-- url     : https://prove2.me/theorems/f7099b28-78b3-5ce7-93d3-63920098f6e1
-- title:
--   public Joint Ideal Blocks actual marginal (Security.PublicKeys)
-- statement:
--   In the `CVQKD.Security.PublicKeys` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Security.publicJointIdealBlocks_actual_marginal`) establishes the following result: The ideal contains the actual retained marginal, and one uniform correlated pair. It does not use the Gaussian reference or two independent uniform keys.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Security.publicJointIdealBlocks_actual_marginal` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Security.publicJointIdealBlocks_actual_marginal (p : F → ℝ) (h : F → Z → K) (ρ : Z × Z → HermitianTC E) (f : F) (a b : K) : publicJointIdealBlocks p h ρ (f,(a,b)) = if a = b then p f • ((Fintype.card K : ℝ)⁻¹ • ∑ zz, ρ zz) else 0`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Security/PublicKeys.lean#L118-L126

import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

noncomputable section
/-! Common public hashing of the actual pair of raw strings. Every finite
public record may remain inside the arbitrary retained Hilbert block E. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open CVQKD
open CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq Z] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [Fintype F] [DecidableEq Z]

theorem CVQKD.Security.publicJointIdealBlocks_actual_marginal (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → HermitianTC E) (f : F) (a b : K) :
    publicJointIdealBlocks p h ρ (f,(a,b)) =
      if a = b then p f • ((Fintype.card K : ℝ)⁻¹ • ∑ zz, ρ zz) else 0 := by sorry
