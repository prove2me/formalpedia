-- Prove2me | Theorems.hex_ef.hex_15.Thm_GlobalTheory_LineForm_ChernFibre_pullback_evalF
-- name    : GlobalTheory.LineForm.ChernFibre.pullback_evalF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:56:40.266492+00:00
-- url     : https://prove2.me/theorems/ef15c18f-f8e9-538d-9285-5633ac91d0f5
-- title:
--   Chern Fibre: pullback eval F
-- statement:
--   The Chern Fibre construction uses the pullback eval F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSumSmul.lean#L93-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSumSmul.lean#L93-L101

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_97.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullThirdStatement
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneousStatement
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_fe.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingBinomialSumEqPolynomialStatement
import Definitions.hex_39.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSumSmul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.ChernFibre

theorem GlobalTheory.LineForm.ChernFibre.pullback_evalF {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] {n n' : ℕ} (A : HolAtlas M n)
    (A' : HolAtlas M' n') (f : M' → M) (hf : A.IsHolo A' f) {ι : Type} (w : ι → A.Pt → Ev n)
    (w' : ι → A'.Pt → Ev n') (hw : ∀ i, A.pullback A' f (fld A (w i)) = fld A' (w' i)) (P : MvPolynomial ι ℝ) :
    A.pullback A' f (evalF A w P) = evalF A' w' P := by sorry
