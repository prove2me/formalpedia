-- Prove2me | Theorems.hex_e9.hex_55.Thm_CVQKD_Discrete_Tests_radial_covariance_security
-- name    : CVQKD.Discrete.Tests.radial_covariance_security
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:49:03.526811+00:00
-- url     : https://prove2.me/theorems/e9553bf1-eda3-539c-a871-f3e0852a103d
-- title:
--   Finite-key composable security of discrete-modulation CVQKD (exact covariance bound)
-- statement:
--   Under the same prepare-and-measure discrete-modulation CVQKD protocol setup as `CVQKD.Discrete.Tests.refined_security`—$n \ge 4$ optical signals ($4 \mid n$), an $m$-state constellation $C$, invertible mixing $M$, arbitrary joint block channel $N$ to a separable adversarial Hilbert space $E$, reconciliation code $D$ ($t$ parity bits, quantization $q$), classical acceptance tests $P$, radial-copy parameters $K \in \mathbb{N}$, $j \ge 1$, $\eta \in (0, 1)$ with $\mathrm{errorBound}(n, K + j - 1, \eta) < 1$, and two-universal verification and privacy-amplification hash families producing $r$-bit tags and $\ell$-bit keys—assume that on every kept parameter matrix $\Lambda \in \mathrm{truncatedDomain}(\eta) \cap (P.\mathrm{removed}(u, v))^c$, the exact covariance inequality holds:
--
--   $$\exists\, x \in (0, 1),\quad R^{-x}\,\bigl(\mathrm{covarianceFactor}(\Lambda, x)\bigr)^n \le \delta.$$
--
--   If $\varepsilon > 0$ and the final key length satisfies
--
--   $$\ell \le 2n - \log_2\!\bigl(\mathrm{radialFactor}(n, K, j, \eta, R, \mathrm{samplingMap}(C, M))\bigr) - t - r - 2\log_2\!\left(\frac{1}{\varepsilon}\right),$$
--
--   then the real and ideal flagged protocol outputs on Eve and all public transcripts are normalized positive trace-class states satisfying
--
--   $$\frac{1}{2}\,\|\rho_{\mathrm{real}} - \rho_{\mathrm{ideal}}\|_1 \le 2^{-r} + P.\mathrm{radialLoss}(K, j, \eta, u, v, \delta) + \frac{\varepsilon}{2}.$$
--
--   This is the exact covariance security result on which `CVQKD.Discrete.Tests.refined_security` directly rests, linking the scalar tilted covariance bound to composable trace-distance security via the radial-copy Gaussian de Finetti reduction.
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.Tests.radial_covariance_security` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`. Only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound` are used. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Refined/Security.lean#L48-L61

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_5b.hex_68.Def_CVQKD_Discrete_Abort_Complete
import Definitions.hex_a3.hex_03.Def_CVQKD_Discrete_Contracted_Endpoint
import Definitions.hex_ca.hex_06.Def_CVQKD_Discrete_Covariance_Security
import Definitions.hex_fa.hex_89.Def_CVQKD_Discrete_Matching_Code
import Definitions.hex_d5.hex_30.Def_CVQKD_Discrete_Protocol_Parameters
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_6d.hex_70.Def_CVQKD_Discrete_Refined_Coupling
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry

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
open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {K j : ℕ} {C : Constellation m} {M : Mixing m}
  (P : Tests n m C M) (N : BlockChannel n E) [SeparableSpace E]
variable {V Tag Key F : Type*} [Fintype V] [Fintype Tag] [Fintype Key] [Fintype F]
  [DecidableEq Tag] [DecidableEq Key] {q : Quantization} {t : ℕ}

theorem CVQKD.Discrete.Tests.radial_covariance_security [Nonempty Key] (D : Code n m t q) (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (hj : 0 < j) (herr : errorBound n (K+j-1) η < 1) (u v : ℝ) {R δ : ℝ} (hR : 0 < R) (hd : 0 ≤ δ)
    (hcost : CovarianceTest n η R δ (P.removed u v)ᶜ)
    (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag) (hv : TwoUniversal w tag)
    (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → RawTargets n → Key) (hh : TwoUniversal p h)
    (ell r : ℕ) (hkey : Fintype.card Key = 2^ell)
    (htag : Fintype.card Tag = 2^r) {ε : ℝ} (hε : 0 < ε)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) -
      Real.logb 2 (radialFactor n K j η R (samplingMap C M)) -
      (t : ℝ) - (r : ℝ) - 2 * Real.logb 2 (1 / ε)) :
    DiscreteSecurity C N D P.score w hw tag p h
      (((2 : ℝ)^r)⁻¹ + P.radialLoss K j η u v δ + ε/2) := by sorry
