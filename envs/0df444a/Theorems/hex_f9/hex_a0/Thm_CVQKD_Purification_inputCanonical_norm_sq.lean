-- Prove2me | Theorems.hex_f9.hex_a0.Thm_CVQKD_Purification_inputCanonical_norm_sq
-- name    : CVQKD.Purification.inputCanonical_norm_sq
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:29.390988+00:00
-- url     : https://prove2.me/theorems/f9a08c66-8290-5361-bd7d-98c7804a301c
-- title:
--   input Canonical norm sq (Purification.PhysicalRecovery)
-- statement:
--   In the `CVQKD.Purification.PhysicalRecovery` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Purification.inputCanonical_norm_sq`) establishes the formalized property **input Canonical norm sq** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 14 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Purification.inputCanonical_norm_sq` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Purification.inputCanonical_norm_sq (n K : ℕ) (rho : TC (EveSpace (Occupation (ABModes n)) E)) (hr : rho.val.IsPositive) (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) : ‖canonicalVector n K (inputMarginal n K rho)‖ ^ 2 = (trace rho).re`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Purification/PhysicalRecovery.lean#L87-L91

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_21.hex_ce.Def_CVQKD_Purification_CanonicalMarginals
import Definitions.hex_e6.hex_b8.Def_CVQKD_Purification_CanonicalVector
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_a9.hex_32.Def_CVQKD_Purification_PhysicalFlagProperties
import Definitions.hex_77.hex_33.Def_CVQKD_Purification_PhysicalFlagProperties_GaussExt
import Definitions.hex_00.hex_f9.Def_CVQKD_Purification_PhysicalRecovery
import Definitions.hex_eb.hex_5c.Def_CVQKD_Purification_PhysicalRecoveryDefinitions
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open CVQKD
open CVQKD.Purification
open CVQKD.TraceClass CVQKD.Fock CVQKD.Resolution CVQKD.Invariant CVQKD.Operator Matrix
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Purification.inputCanonical_norm_sq (n K : ℕ)
    (rho : TC (EveSpace (Occupation (ABModes n)) E)) (hr : rho.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) :
    ‖canonicalVector n K (inputMarginal n K rho)‖ ^ 2 = (trace rho).re := by sorry
