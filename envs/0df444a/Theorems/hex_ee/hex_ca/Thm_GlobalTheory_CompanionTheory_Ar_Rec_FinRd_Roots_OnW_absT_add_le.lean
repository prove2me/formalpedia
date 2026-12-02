-- Prove2me | Theorems.hex_ee.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_Roots_OnW_absT_add_le
-- name    : GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.OnW.absT_add_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T15:00:51.140324+00:00
-- url     : https://prove2.me/theorems/eeca7a47-1240-5368-8165-6383c7c03e78
-- title:
--   On W: abs T add le
-- statement:
--   The On W construction uses the abs T add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginFrameHeightEstimate.lean#L75-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginFrameHeightEstimate.lean#L75-L105

import Mathlib
import Definitions.hex_28.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFrameVec
import Definitions.hex_94.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameArchimedeanStatement
import Definitions.hex_76.hex_95.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameNonarchimedeanStatement
import Definitions.hex_c1.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteResidueAbsoluteValueStatement
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_24.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DiscriminantValuationDifferentStatement
import Definitions.hex_6e.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NonarchValuationOfPrimeStatement
import Definitions.hex_c8.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsElementSamePrimeCountStatement
import Definitions.hex_da.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameHeightEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open AlgebraicGeometry CategoryTheory
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.FinRd GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.OnW
open UniqueFactorizationMonoid
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {l : Level H}
  {c : Coeff l}

theorem GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.OnW.absT_add_le (p : ℕ) [hp : Fact p.Prime] (la : HeightOneSpectrum (𝓞 c.F)) (T : CDVR) (e : ℕ) (he : 0 < e)
    (hr : 0 < ramOverZ la) (x y : T.Fr) :
    FinRd.absT p la T e (x + y) ≤ max (FinRd.absT p la T e x) (FinRd.absT p la T e y) := by sorry
