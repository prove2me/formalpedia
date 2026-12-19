-- Prove2me | Theorems.hex_e1.hex_4e.Thm_CVQKD_Parallel_SourceReplacement_sequential_bra
-- name    : CVQKD.Parallel.SourceReplacement.sequential_bra
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:28.850154+00:00
-- url     : https://prove2.me/theorems/e14ebe76-7b64-530a-8e95-a8d04f4d0b01
-- title:
--   sequential bra (Parallel.SourceReplacement.Regrouping)
-- statement:
--   In the `CVQKD.Parallel.SourceReplacement.Regrouping` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Parallel.SourceReplacement.sequential_bra`) establishes the following result: The sequential Alice/Bob optical bra is the original recorded joint bra.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 11 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.SourceReplacement.sequential_bra` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Parallel.SourceReplacement.sequential_bra (n : ℕ) (α β : Outcome n) (ψ : EveSpace (Occupation (ABModes n)) E) : eveBra (opticalCoherent β) (eveBra (opticalCoherent α) (abEveSplit n ψ)) = eveBra (opticalCoherent (packAB n α β)) ψ`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/SourceReplacement/Regrouping.lean#L138-L147

import Definitions.hex_b2.hex_02.Def_CVQKD_Components_OpticalRegrouping
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_95.hex_0a.Def_CVQKD_Parallel_SourceReplacement_Regrouping
import Definitions.hex_7d.hex_7e.Def_CVQKD_Parallel_SourceReplacement_Regrouping_GaussExt
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Full occupation regrouping and the action of an arbitrary bounded block map
on the transmitted subsystem. No finite occupation projection is used. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.SourceReplacement
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.Components CVQKD.TraceClass
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Parallel.SourceReplacement.sequential_bra (n : ℕ) (α β : Outcome n)
    (ψ : EveSpace (Occupation (ABModes n)) E) :
    eveBra (opticalCoherent β) (eveBra (opticalCoherent α) (abEveSplit n ψ)) =
      eveBra (opticalCoherent (packAB n α β)) ψ := by sorry
