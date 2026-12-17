-- Prove2me | Theorems.hex_ff.hex_f1.Thm_GlobalTheory_ShFam_ToroidalCompactificationData_hodge_smoothOn
-- name    : GlobalTheory.ShFam.ToroidalCompactificationData.hodge_smoothOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:45:47.013607+00:00
-- url     : https://prove2.me/theorems/fff1df72-3881-5f03-a081-90fcf53e3623
-- title:
--   Toroidal Compactification Data: hodge smooth On
-- statement:
--   The Toroidal Compactification Data construction uses the hodge smooth On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricSmoothOffBoundary.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricSmoothOffBoundary.lean#L10-L20

import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_4e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricOnSetStatement
import Definitions.hex_ce.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeSmoothConjStatement
import Definitions.hex_9f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeGramNearPointStatement
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricSmoothOffBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false

theorem GlobalTheory.ShFam.ToroidalCompactificationData.hodge_smoothOn : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (x : ToroidalCompactificationData s) (σ : κ.c.F →+* ℂ), (x.hodge σ).SmoothOn (manifold s.T.Z σ) {y | ¬ LiesIn y (genBd s.T.Z)} := by sorry
