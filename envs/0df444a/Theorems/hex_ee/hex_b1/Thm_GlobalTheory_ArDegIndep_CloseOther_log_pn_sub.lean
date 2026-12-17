-- Prove2me | Theorems.hex_ee.hex_b1.Thm_GlobalTheory_ArDegIndep_CloseOther_log_pn_sub
-- name    : GlobalTheory.ArDegIndep.CloseOther.log_pn_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:32:34.520381+00:00
-- url     : https://prove2.me/theorems/eeb116d0-dcae-529b-861b-a270fdaca1f6
-- title:
--   Close Other: log pn sub
-- statement:
--   The Close Other construction uses the log pn sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCorrectionConvergesLocally.lean#L51-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCorrectionConvergesLocally.lean#L51-L62

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChgEqChgWith
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_b1.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGradedNormLeOfComparable
import Definitions.hex_d4.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedFormComparisonPosSemidef
import Definitions.hex_8c.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCorrectionConvergesLocally
import Theorems.hex_dc.hex_a9.Thm_GlobalTheory_AdaptedPeriods_exists_adapted
import Theorems.hex_db.hex_cb.Thm_GlobalTheory_IsSymplecticBasis_exists_adapted
import Theorems.hex_ea.hex_69.Thm_GlobalTheory_PointOfFrames_exists_adapted
import Theorems.hex_12.hex_08.Thm_GlobalTheory_TrueGeo_ExtConj_pts
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_ZH_GradedCharts_exists_adapted
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr Filter Topology
open GlobalTheory.ArDegIndep
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix
open Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.GradedNorm
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ArDegIndep GlobalTheory.ArDegIndep.CloseOther
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e) {σ : F →+* ℂ}

theorem GlobalTheory.ArDegIndep.CloseOther.log_pn_sub (G G' : EigMet Z (embOf e σ)) (n : Letter Dw → ℤ) (f : Y.Y.FnC σ) (p : Y.Y.pts σ)
    (h : 0 < pn Y.Y σ _ (Y.met G n) f p) :
    Real.log (pn Y.Y σ _ (Y.met G n) f p) - Real.log (pn Y.Y σ _ (Y.met G' n) f p) =
      ∑ w : Letter Dw, (n w : ℝ) * (Real.log (grSq (G.gram _ (Y.exists_adapted p).choose.2 w.1) w.2) -
        Real.log (grSq (G'.gram _ (Y.exists_adapted p).choose.2 w.1) w.2)) := by sorry
