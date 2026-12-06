-- Prove2me | Theorems.hex_f3.hex_71.Thm_GlobalTheory_ArcDetect_exists_split
-- name    : GlobalTheory.ArcDetect.exists_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T23:29:11.626655+00:00
-- url     : https://prove2.me/theorems/f371edab-a215-5a96-b10d-86678fc31f80
-- title:
--   Arc Detect: exists split
-- statement:
--   The Arc Detect construction uses the exists split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsFamilyMemberFunctionalNeZero.lean#L139-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsFamilyMemberFunctionalNeZero.lean#L139-L159

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_0c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecEqOfSecBCIdOne
import Definitions.hex_cf.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FreqRealNonnegIntegral
import Definitions.hex_91.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyUnifWitnessDataOfIsUnf
import Definitions.hex_24.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFjNeZeroAtSplitPoint
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TransvInOfHasPrinc
import Definitions.hex_af.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SumReCmTypeEqHalfTrace
import Definitions.hex_3d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmLettersIsLieBasisAlongArcStatement
import Definitions.hex_ee.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCoeffNeZeroOfFourierJacobiArcDatumStatement
import Definitions.hex_b7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCmArcDataAtSplitIsotropicPointStatement
import Definitions.hex_0b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFamilyMemberFunctionalNeZero
import Theorems.hex_5d.hex_45.Thm_GlobalTheory_AppellHumbert_exists_split
import Theorems.hex_14.hex_30.Thm_GlobalTheory_ArcInputCompare_exists_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcDetect
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.ArcDetect.exists_split {r : ℕ} (X₀ : Data E r) (X : DataX E r) (hX : X.toData = X₀) (la : Wt X₀.Ψ r)
    (P : Frame X₀.Ψ r → ℂ) (c₁ w : ℝ) (q g : ℕ) (hq : X₀.p0 = q) (hg : X.g = g)
    (hdom : X₀.IsDominant la) (hc : 0 < c₁) (hw : 1 ≤ w) (hspr : (∑ τ, X₀.spread la τ) ≤ w) (hr : (r : ℝ) ≤ w)
    (hχ : ∀ gm ∈ X₀.Γ, X₀.χ la gm = 1) (hP : P ∈ X₀.SS la) (hP' : P ∉ X₀.SSgt la c₁) :
    ∃ (ξ : Fin r → E) (ν : X₀.Ψ → ℝ) (x : Frame X₀.Ψ r) (lam : Fin (r - 2) → Fin r → E),
      X₀.IsIso ξ ∧ ∑ τ, ν τ ≤ c₁ ∧ x ∈ X₀.dom ∧ SplitData X ξ (LaQ E r q g X.NA X.NC c₁ w) (hX ▸ x) lam ∧
      (∀ m ∈ X₀.Λp ξ, ∃ e : E, e • ξ ∈ X₀.Λ ∧
        ((nQ E r g X.NA X.NC c₁ w : ℕ) : ℂ) • X₀.aproj x ξ (X₀.embV m) = X₀.embV (e • ξ)) ∧
      X₀.fj la ξ ν P x ≠ 0 := by sorry
