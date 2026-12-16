-- Prove2me | Theorems.hex_df.hex_f5.Thm_GlobalTheory_ShFam_MetLaws_frameCo_lact
-- name    : GlobalTheory.ShFam.MetLaws.frameCo_lact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:01:49.484501+00:00
-- url     : https://prove2.me/theorems/dff5af6e-e609-5989-9a5a-c55404274591
-- title:
--   Met Laws: frame Co lact
-- statement:
--   The Met Laws construction uses the frame Co lact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MetricPullbackGramAndInvariance.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MetricPullbackGramAndInvariance.lean#L19-L26

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_5d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramTransformOfCoordinateChangeStatement
import Definitions.hex_84.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramInvariantUnderGroupActionStatement
import Definitions.hex_52.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPfA
import Definitions.hex_84.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricPullbackGramAndInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.MetLaws
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up Formalism.UG

theorem GlobalTheory.ShFam.MetLaws.frameCo_lact {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {j : ℕ} (hj : j ≤ r)
    {Tau : Type} (ι : Tau → X.Ψ) (γ : GL (Fin r) E) (x : Frame X.Ψ r) (t : Tau) :
    frameCo X hj (lact γ x) (ι t) = (toUpq X hj ι γ t).1 * frameCo X hj x (ι t) := by sorry
