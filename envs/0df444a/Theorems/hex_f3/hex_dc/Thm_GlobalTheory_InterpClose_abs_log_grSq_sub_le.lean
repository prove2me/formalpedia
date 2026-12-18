-- Prove2me | Theorems.hex_f3.hex_dc.Thm_GlobalTheory_InterpClose_abs_log_grSq_sub_le
-- name    : GlobalTheory.InterpClose.abs_log_grSq_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:46:43.998661+00:00
-- url     : https://prove2.me/theorems/f3dc8ee2-ba6c-5d9c-9760-d0b6a5c1212d
-- title:
--   Interp Close: abs log gr Sq sub le
-- statement:
--   The Interp Close construction uses the abs log gr Sq sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TruncatedPotentialApproximation.lean#L111-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TruncatedPotentialApproximation.lean#L111-L170

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_9e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGradedNormLeOfComparableStatement
import Definitions.hex_4d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedFormComparisonPosSemidefStatement
import Definitions.hex_d9.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialApproximation
import Theorems.hex_dc.hex_a9.Thm_GlobalTheory_AdaptedPeriods_exists_adapted
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_db.hex_cb.Thm_GlobalTheory_IsSymplecticBasis_exists_adapted
import Theorems.hex_ea.hex_69.Thm_GlobalTheory_PointOfFrames_exists_adapted
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_ZH_GradedCharts_exists_adapted
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.GradedNorm
open scoped ComplexOrder
open GlobalTheory GlobalTheory.InterpClose
variable {D : D7} {O : Setup D} {x : ToroidalCompactificationData O.s} {P : PolOf x O.Φ}

theorem GlobalTheory.InterpClose.abs_log_grSq_sub_le (hW : O.CoreWith x P) (c : O.s.Comp) {R : ℝ} (hR : 2 ≤ R) (σ : D.what₂.LL →+* ℂ)
    (z : Pts (O.var c) σ) (hz : (O.Φ.C c).π (under z) ∉ genBd O.s.T.Z) (hr : O.met.r c σ z ≤ Real.sqrt R)
    (w : Letter O.S.Dw) :
    |Real.log (grSq ((x.eigMetAt (embOf O.κ.e σ) (some R)).gram _ ((O.Φ.C c).exists_adapted z).choose.2 w.1) w.2) -
      Real.log (grSq ((x.eigMetAt (embOf O.κ.e σ) none).gram _ ((O.Φ.C c).exists_adapted z).choose.2 w.1) w.2)| ≤
      2 * (O.S.Dw.mult w.1 : ℝ) * (2 / R) := by sorry
