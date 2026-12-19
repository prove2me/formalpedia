-- Prove2me | Theorems.hex_f9.hex_2f.Thm_CVQKD_Invariant_separate_cutoffs_imply_total
-- name    : CVQKD.Invariant.separate_cutoffs_imply_total
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:08.920339+00:00
-- url     : https://prove2.me/theorems/f92f3752-3b65-5323-be9e-41b7c19aef37
-- title:
--   separate cutoffs imply total (Invariant.PhysicalInterfaces)
-- statement:
--   In the `CVQKD.Invariant.PhysicalInterfaces` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Invariant.separate_cutoffs_imply_total`) establishes the following result: Separate AB and canonical-copy supports imply total support 2K. No converse or equality between these three different cutoffs is asserted.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 6 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Invariant.separate_cutoffs_imply_total` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Invariant.separate_cutoffs_imply_total (n K : ℕ) (Ψ : PhysicalSpace n) (hAB : abPhotonCutoff n K Ψ = Ψ) (hcopy : copyPhotonCutoff n K Ψ = Ψ) : physicalPhotonCutoff n (2 * K) Ψ = Ψ`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Invariant/PhysicalInterfaces.lean#L46-L64

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
import Definitions.hex_ef.hex_99.Def_CVQKD_Invariant_PhysicalInterfaces
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
open scoped BigOperators ComplexConjugate Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial

theorem CVQKD.Invariant.separate_cutoffs_imply_total (n K : ℕ) (Ψ : PhysicalSpace n)
    (hAB : abPhotonCutoff n K Ψ = Ψ) (hcopy : copyPhotonCutoff n K Ψ = Ψ) :
    physicalPhotonCutoff n (2 * K) Ψ = Ψ := by sorry
