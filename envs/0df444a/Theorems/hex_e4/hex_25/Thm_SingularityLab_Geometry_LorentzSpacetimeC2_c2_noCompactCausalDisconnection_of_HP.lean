-- Prove2me | Theorems.hex_e4.hex_25.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_c2_noCompactCausalDisconnection_of_HP
-- name    : SingularityLab.Geometry.LorentzSpacetimeC2.c2_noCompactCausalDisconnection_of_HP
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T02:28:35.046878+00:00
-- url     : https://prove2.me/theorems/e4253de0-85bc-517b-b72d-3f86a3f760d9
-- title:
--   No compact causal disconnection under chronology and causal conjugacy
-- statement:
--   For the same actual C² spacetime, chronology and the existence of conjugate points on every actual maximal causal geodesic imply `C2NoCompactCausalDisconnection`: no compact set separates every prescribed causal connector between the escaping endpoint sequences. No external global-core provider, affine completeness, global hyperbolicity or noncompact Cauchy surface is assumed.
--
--   The underlying carrier has the source's smooth atlas, is Hausdorff and second-countable, and is modeled on a finite-dimensional real normed space. The Lorentz metric has the actual C² regularity encoded by `LorentzSpacetimeC2`; these are not arbitrary proposition-valued replacement assumptions.
--
--   This platform item supplies the exact source theorem statement with its actual, separately published definition context. The original source proof is retained in the frozen project; its full platform proof transplant is separate. Open/Proved status on the platform must be read independently of statement confirmation.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2HP1970CausalCoreProof.lean, SingularityLab.Geometry.LorentzSpacetimeC2.c2_noCompactCausalDisconnection_of_HP, lines 29–39. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; verified original source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2HP1970CausalCoreProof.lean#L29-L39. The exact source-backed statement and complete accepted proof are published on the platform.
--
--   Published software citation: He Wang, Singularity Theorems Formalization, version 0.1.0. GitHub v0.1.0: https://github.com/iphysresearch/singularity-theorems-formalization/tree/v0.1.0 . Versioned declaration source: https://github.com/iphysresearch/singularity-theorems-formalization/blob/v0.1.0/SingularityLab/Geometry/C2HP1970CausalCoreProof.lean#L29-L39 . Zenodo DOI: https://doi.org/10.5281/zenodo.25089525 . ORCID: 0000-0002-1353-391X. License: Apache-2.0 for source code and documentation; CC BY 4.0 only for separately enumerated author-owned PDF appendices (none included in this software release).

import Mathlib
import Definitions.hex_00.hex_f2.Def_SingularityLab_C2Context_Geometry_C2HPDefs
import Definitions.hex_e3.hex_e4.Def_SingularityLab_C2Context_Geometry_C2HPGlobalBridge
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
open Set Filter Topology
open SingularityLab.Geometry
open SingularityLab.Geometry.LorentzSpacetimeC2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

theorem SingularityLab.Geometry.LorentzSpacetimeC2.c2_noCompactCausalDisconnection_of_HP
    (hchr : S.C2IsChronological) (hconj : S.C2AllCausalGeodesicsConjugate) :
    S.C2NoCompactCausalDisconnection := by sorry
