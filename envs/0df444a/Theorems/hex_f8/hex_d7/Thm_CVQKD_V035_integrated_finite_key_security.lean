-- Prove2me | Theorems.hex_f8.hex_d7.Thm_CVQKD_V035_integrated_finite_key_security
-- name    : CVQKD.V035.integrated_finite_key_security
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:30:47.543142+00:00
-- url     : https://prove2.me/theorems/f8d74c03-dcba-5fee-beda-907bd24b1d2d
-- title:
--   Integrated v0.35/v0.36 finite-key composable security of Gaussian-modulated CVQKD
-- statement:
--   Consider the complete batched prepare-and-measure Gaussian-modulated heterodyne CVQKD protocol $P$ over $n$ optical signals ($4 \mid n$, $n \ge 4$) with $m$-bit error-correction syndrome, $r$-bit verification tag, quantization $q$, finite verification seed register $V$, and normalised tangent-score parameter estimation, facing an arbitrary coherent whole-block trace-class CPTP attack $\mathcal{N} : \mathrm{BlockChannel}(n, E)$ on the $n$-mode bosonic Fock space with an arbitrary complete separable complex adversarial Hilbert space $E$ and continuous measurement records.
--
--   Let $\mathrm{cutoff} \in \mathbb{N}$ and $\eta \in (0, 1)$ satisfy the Gaussian de Finetti scalar-tail condition $\mathrm{errorBound}(n, \mathrm{cutoff}, \eta) < 1$. Let $t > 0$, $0 < u < n/2$, $\bar{\chi} \in \mathbb{R}$, and let $\mathrm{reference} \in \mathbb{R}^4$ be a strictly physical covariance reference (`StrictPhysical reference`). Suppose $\kappa_H > 0$ and $c \in \mathbb{R}$ satisfy the intercept bound $\mathrm{explicitIntercept}(\mathrm{reference}) \le c$, the positive-semidefinite tangent-rounding condition $((P.\mathrm{data}.\mathrm{score}.\mathrm{scale}\,\kappa_H).\mathrm{difference}\,(\mathrm{explicitGradient}\,\mathrm{reference})).\mathrm{psd}$, and the normalised Holevo cap $c + \kappa_H P.\mathrm{data}.\tau / \kappa_-(n, u) \le \bar{\chi}$. Suppose privacy amplification uses a two-universal hash family $(p, \mathrm{hash})$ into a nonempty finite key space $K$ of cardinality $|K| = 2^\ell$, and for $\varepsilon_{\mathrm{PA}} > 0$ the extractable key length satisfies
--
--   $$\ell \le 2n - n\bar{\chi} - m - r - \Delta_{\mathrm{fin}}(n, \mathrm{cutoff}, \eta, t) - 2\log_2\!\left(\frac{1}{\varepsilon_{\mathrm{PA}}}\right).$$
--
--   Then the complete actual flagged output state $\rho_{\mathrm{actual}}$ and ideal flagged output state $\rho_{\mathrm{ideal}}$ (retaining both final keys, the full public transcript with privacy-amplification seed announced only on acceptance, both abort branches, and Eve's quantum register $E$, without renormalising accepted states) satisfy both composable security and correctness:
--
--   $$\frac{1}{2}\,\|\rho_{\mathrm{actual}} - \rho_{\mathrm{ideal}}\|_1 \le \varepsilon_{\mathrm{red}}(n, \mathrm{cutoff}, \eta, P.\mathrm{data}.A, P.\mathrm{data}.B, t, u) + 2^{-r} + \frac{\varepsilon_{\mathrm{PA}}}{2}$$
--
--   $$\text{and}\qquad \mathrm{outputMismatchMass}(P.\mathrm{data}.\mathrm{toKernel}, \rho_{\mathrm{actual}}) \le 2^{-r}.$$
--
--   This is the main finite-key composable security and correctness theorem (Theorem 4.1 of the v0.36 paper) for Gaussian-modulated CVQKD without active global symmetrisation. Every Gaussian amplitude certificate, optical de Finetti and energy-cutoff reduction, full-record witness, classical leakage bound, and infinite-dimensional operator leftover-hashing bound is constructed and proved formally.
--
--   **Formalization Note:** Formalized verbatim from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (the `V035` namespace is intentional and exact for v0.36; `CVQKD.Main.finite_key_security` is the public unversioned entry point for `CVQKD.V035.integrated_finite_key_security`). Only the three standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound` are used. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/V035/IntegratedSecurity.lean#L33-L86

import Definitions.hex_ec.hex_b3.Def_CVQKD_Batched_Native
import Definitions.hex_16.hex_79.Def_CVQKD_Batched_Output
import Definitions.hex_2d.hex_dc.Def_CVQKD_Batched_Protocol
import Definitions.hex_85.hex_13.Def_CVQKD_Batched_Theorem
import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_d8.hex_b5.Def_CVQKD_Compat_QuantumInfoGauss
import Definitions.hex_31.hex_f1.Def_CVQKD_Energy_RecordedTruncation
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_7d.hex_0e.Def_CVQKD_HolevoScore_Certificate
import Definitions.hex_80.hex_3b.Def_CVQKD_HolevoScore_Geometry
import Definitions.hex_1f.hex_8b.Def_CVQKD_HolevoScore_Kernel_Adapter
import Definitions.hex_f8.hex_a6.Def_CVQKD_HolevoScore_Kernel_Output
import Definitions.hex_96.hex_d4.Def_CVQKD_HolevoScore_Kernel_Prehash
import Definitions.hex_43.hex_e8.Def_CVQKD_HolevoScore_Majorant
import Definitions.hex_c7.hex_e9.Def_CVQKD_HolevoScore_MajorantGradient
import Definitions.hex_92.hex_dd.Def_CVQKD_HolevoScore_MajorantRounding
import Definitions.hex_6b.hex_e6.Def_CVQKD_HolevoScore_Normalized
import Definitions.hex_8a.hex_5a.Def_CVQKD_HolevoScore_NormalizedRounding
import Definitions.hex_3a.hex_b7.Def_CVQKD_HolevoScore_Protocol
import Definitions.hex_85.hex_1b.Def_CVQKD_Integration_ThresholdFields
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_c6.hex_70.Def_CVQKD_Parallel_Probability_ConfidenceCore
import Definitions.hex_6f.hex_97.Def_CVQKD_Parallel_Reconciliation_PrehashActual
import Definitions.hex_4e.hex_79.Def_CVQKD_Parallel_Reconciliation_PrehashActual_GaussExt
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_6b.hex_cf.Def_CVQKD_Parallel_Reconciliation_PrehashVerification
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_a9.hex_32.Def_CVQKD_Purification_PhysicalFlagProperties
import Definitions.hex_77.hex_33.Def_CVQKD_Purification_PhysicalFlagProperties_GaussExt
import Definitions.hex_18.hex_ae.Def_CVQKD_SecondSimplification_ProjectedReduction
import Definitions.hex_f6.hex_26.Def_CVQKD_SecondSimplification_SourcePM
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_51.hex_f2.Def_CVQKD_Security_ClassicalRefinement
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_ae.hex_b7.Def_CVQKD_V035Parallel_Classical_Extraction
import Definitions.hex_da.hex_94.Def_CVQKD_V035Parallel_Optical_Recovery
import Definitions.hex_21.hex_d8.Def_CVQKD_V035_GaussianInterface
import Definitions.hex_01.hex_97.Def_CVQKD_V035_Protocol
import Definitions.hex_b8.hex_95.Def_CVQKD_VirtualSymmetry_CanonicalComparison
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt
import Definitions.hex_5c.hex_c9.Def_CVQKD_VirtualSymmetry_ControlledTransport
import Definitions.hex_fc.hex_ea.Def_CVQKD_VirtualSymmetry_ControlledTransportMarginal
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt
import Definitions.hex_77.hex_2a.Def_CVQKD_VirtualSymmetry_FlagUndo
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference
import Definitions.hex_ec.hex_85.Def_CVQKD_VirtualSymmetry_MeasuredRecovery
import Definitions.hex_d5.hex_f4.Def_CVQKD_VirtualSymmetry_MeasuredRecovery_GaussExt

noncomputable section
/-! Integrated v0.35 native prepare-and-measure joint-key security.
The Gaussian pointwise certificate, actual full-record optical construction,
and contributed general classical extraction theorem are composed explicitly. The test is normalised,
the strictly positive Holevo multiplier remains in the cap, and the global
analytic inequality is discharged by the constructed, symbolically rounded
tangent witness. Both keys, Eve, actual public marginal and abort outputs are
the existing literal batched output, not a surrogate accepted-only state. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical CVQKD.Resolution
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.V035
open CVQKD.HolevoScore CVQKD.SecondSimplification CVQKD.Amplitude CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Operator CVQKD.Heterodyne CVQKD.Purification CVQKD.Components CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation CVQKD.Parallel.Probability CVQKD.Security CVQKD.Integration CVQKD.Energy
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : CVQKD.V035.Protocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

theorem CVQKD.V035.integrated_finite_key_security
    (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E)
    (cutoff : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (herr : errorBound n cutoff η < 1) (t u chiBar : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (reference : Fin 4 → ℝ) (href : StrictPhysical reference)
    (kappaH c : ℝ) (hkappaH : 0 < kappaH)
    (hc : explicitIntercept reference ≤ c)
    (hround : ((P.data.score.scale kappaH).difference (explicitGradient reference)).psd)
    (hcap : c + kappaH * P.data.tau / kappaMinus n u ≤ chiBar)
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) (εPA : ℝ) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2*n - n*chiBar - m - r - Batched.deltaFin n cutoff η t -
      2*Real.logb 2 (1/εPA)) :
    (1/2 : ℝ) * ‖Batched.nativeActualFlaggedState P.data.toKernel sourceParameter attack p hash -
      Batched.nativeIdealFlaggedState P.data.toKernel sourceParameter attack p hash‖ ≤
        Batched.epsilonRed n cutoff η P.data.A P.data.B t u + (2 : ℝ)^(-(r : ℤ)) + εPA/2 ∧
    Batched.outputMismatchMass P.data.toKernel
      (Batched.nativeActualFlaggedState P.data.toKernel sourceParameter attack p hash) ≤
        (2 : ℝ)^(-(r : ℤ)) := by sorry
