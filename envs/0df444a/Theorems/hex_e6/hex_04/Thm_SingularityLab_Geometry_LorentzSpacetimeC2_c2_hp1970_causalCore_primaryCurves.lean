-- Prove2me | Theorems.hex_e6.hex_04.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_c2_hp1970_causalCore_primaryCurves
-- name    : SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_causalCore_primaryCurves
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T02:30:54.898852+00:00
-- url     : https://prove2.me/theorems/e604a9fd-5e65-5f64-ac0e-dd9b9adf7743
-- title:
--   Hawking–Penrose causal core for primary curves and both trapped-set directions
-- statement:
--   For a connected four-dimensional actual C² Lorentz spacetime, assume primary-curve chronology and conjugate points on every actual maximal causal geodesic. The existence of either an actual future trapped set or an actual past trapped set is impossible:
--   $$\operatorname{Chronology}\;\land\;\operatorname{AllCausalConjugacy}\;\land\;(\exists Z\,\operatorname{FutureTrapped}(Z)\;\lor\;\exists Z\,\operatorname{PastTrapped}(Z))\;\Longrightarrow\;\bot.$$
--   The primary curve predicates and the trapped sets' compact horismos are the actual definitions. No external global-core conclusion is assumed.
--
--   The underlying carrier has the source's smooth atlas, is Hausdorff and second-countable, and is modeled on a finite-dimensional real normed space. The Lorentz metric has the actual C² regularity encoded by `LorentzSpacetimeC2`; these are not arbitrary proposition-valued replacement assumptions.
--
--   This platform item supplies the exact source theorem statement with its actual, separately published definition context. The original source proof is retained in the frozen project; its full platform proof transplant is separate. Open/Proved status on the platform must be read independently of statement confirmation.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2HP1970PrimaryCurves.lean, SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_causalCore_primaryCurves, lines 61–71. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; verified original source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2HP1970PrimaryCurves.lean#L61-L71. The exact source-backed statement and complete accepted proof are published on the platform.
--
--   Published software citation: He Wang, Singularity Theorems Formalization, version 0.1.0. GitHub v0.1.0: https://github.com/iphysresearch/singularity-theorems-formalization/tree/v0.1.0 . Versioned declaration source: https://github.com/iphysresearch/singularity-theorems-formalization/blob/v0.1.0/SingularityLab/Geometry/C2HP1970PrimaryCurves.lean#L61-L71 . Zenodo DOI: https://doi.org/10.5281/zenodo.25089525 . ORCID: 0000-0002-1353-391X. License: Apache-2.0 for source code and documentation; CC BY 4.0 only for separately enumerated author-owned PDF appendices (none included in this software release).

import Mathlib
import Definitions.hex_cd.hex_3f.Def_SingularityLab_C2Context_Geometry_C2HPCurveEndpointDictionary
import Definitions.hex_00.hex_f2.Def_SingularityLab_C2Context_Geometry_C2HPDefs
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

theorem SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_causalCore_primaryCurves (hconn : ConnectedSpace X)
    (hdim : Module.finrank ℝ E = 4) (hchr : S.C2HPIsChronological)
    (hconj : S.C2AllCausalGeodesicsConjugate)
    (htrap : (∃ Z : Set X, S.C2HPIsFutureTrapped Z) ∨
      (∃ Z : Set X, S.C2HPIsPastTrapped Z)) : False := by sorry
