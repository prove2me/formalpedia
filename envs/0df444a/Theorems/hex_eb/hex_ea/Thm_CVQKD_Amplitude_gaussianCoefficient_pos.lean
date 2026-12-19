-- Prove2me | Theorems.hex_eb.hex_ea.Thm_CVQKD_Amplitude_gaussianCoefficient_pos
-- name    : CVQKD.Amplitude.gaussianCoefficient_pos
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:11.259981+00:00
-- url     : https://prove2.me/theorems/ebea61a7-9bf7-5111-9948-168b6abd17b4
-- title:
--   gaussian Coefficient pos (Amplitude.GaussianFrame)
-- statement:
--   In the `CVQKD.Amplitude.GaussianFrame` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Amplitude.gaussianCoefficient_pos`) establishes the formalized property **gaussian Coefficient pos** within the Gaussian pointwise amplitude certificates and Gaussian-frame constructions framework.
--
--   Module context: Finite-frame reconstruction for the actual flagged-twirl canonical purification and the original full normalized Gaussian family.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 11 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Amplitude.gaussianCoefficient_pos` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Amplitude.gaussianCoefficient_pos (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1) : 0 < deFinettiCoefficient n K η`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Amplitude/GaussianFrame.lean#L15-L18

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4a.hex_bf.Def_CVQKD_Operator_Definitions_GaussExt
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_62.hex_1a.Def_CVQKD_Operator_SectorDefect
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt

noncomputable section
/-! Finite-frame reconstruction for the actual flagged-twirl canonical
purification and the original full normalized Gaussian family. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace ContinuousLinearMap
open scoped ComplexOrder
open CVQKD
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant CVQKD.Fock CVQKD.Resolution

theorem CVQKD.Amplitude.gaussianCoefficient_pos (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1) :
    0 < deFinettiCoefficient n K η := by sorry
