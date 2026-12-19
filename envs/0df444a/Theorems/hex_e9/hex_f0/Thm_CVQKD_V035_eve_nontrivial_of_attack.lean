-- Prove2me | Theorems.hex_e9.hex_f0.Thm_CVQKD_V035_eve_nontrivial_of_attack
-- name    : CVQKD.V035.eve_nontrivial_of_attack
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:26:22.371722+00:00
-- url     : https://prove2.me/theorems/e9f00013-4e58-56ce-a330-d5e9e250f82d
-- title:
--   eve nontrivial of attack (V035.Channel)
-- statement:
--   In the `CVQKD.V035.Channel` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.V035.eve_nontrivial_of_attack`) establishes the formalized property **eve nontrivial of attack** within the integrated finite-key Gaussian-modulated CVQKD security theorems (v0.35/v0.36 namespace) framework.
--
--   Module context: A CPTP attack with a normalised source already forces Eve's output space to be nonzero. This discharges the auxiliary Nontrivial instance used by the purification construction instead of restricting the final attack theorem.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 4, importing 3 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.V035.eve_nontrivial_of_attack` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.V035.eve_nontrivial_of_attack {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E] (n : ℕ) (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter) (attack : CVQKD.Channels.BlockChannel n E) : Nontrivial E`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/V035/Channel.lean#L12-L24

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_f6.hex_26.Def_CVQKD_SecondSimplification_SourcePM

noncomputable section
/-! A CPTP attack with a normalised source already forces Eve's output space
to be nonzero. This discharges the auxiliary Nontrivial instance used by the
purification construction instead of restricting the final attack theorem. -/
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.SecondSimplification

theorem CVQKD.V035.eve_nontrivial_of_attack {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
    (n : ℕ) (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E) : Nontrivial E := by sorry
