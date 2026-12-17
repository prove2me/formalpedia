-- Prove2me | Theorems.hex_f4.hex_ef.Thm_GlobalTheory_GradedCompare_abs_lnRatio_met_le
-- name    : GlobalTheory.GradedCompare.abs_lnRatio_met_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:45:35.163488+00:00
-- url     : https://prove2.me/theorems/f4ef99b0-9f78-556e-a27c-451cc042e02c
-- title:
--   Graded Compare: abs ln Ratio met le
-- statement:
--   The Graded Compare construction uses the abs ln Ratio met le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsLnRatioMetLe.lean#L196-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsLnRatioMetLe.lean#L196-L210

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_96.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparableHermitianFormsDetBounds
import Definitions.hex_22.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLnRatioMetLe
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2e.hex_9d.Thm_GlobalTheory_MatchTerm_Cl_down
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down
import Theorems.hex_12.hex_08.Thm_GlobalTheory_TrueGeo_ExtConj_pts
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GradedCompare
open AlgebraicGeometry CategoryTheory Matrix NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Mean4O
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} {Y : FlagCpt Z e} {σ : F →+* ℂ}

theorem GlobalTheory.GradedCompare.abs_lnRatio_met_le (G G₀ : EigMet Z (embOf e σ)) (n : Letter Dw → ℤ) (p : Y.Y.pts σ) {m : ℝ} (hm : 1 ≤ m)
    (h : ∀ (g : Y.FrameAt p) (τ : E →+* ℂ), Cmp m (G.gram (Y.down p) g τ) (G₀.gram (Y.down p) g τ)) :
    |lnRatio (C := cxSt F) (Y.met G n) (Y.met G₀ n) p| ≤
      (∑ z : Letter Dw, |(n z : ℝ)| * (Dw.mult z.1 : ℝ)) * Real.log m := by sorry
