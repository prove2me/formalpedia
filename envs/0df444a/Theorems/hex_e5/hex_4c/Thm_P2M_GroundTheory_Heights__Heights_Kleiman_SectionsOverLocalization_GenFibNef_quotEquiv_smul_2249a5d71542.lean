-- Prove2me | Theorems.hex_e5.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GenFibNef_quotEquiv_smul_2249a5d71542
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GenFibNef_quotEquiv_smul_2249a5d71542
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:19.646154+00:00
-- url     : https://prove2.me/theorems/e54c5d8c-e455-54ba-8342-3493179a5c3d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Gen Fib Nef quot Equiv smul 2249a5d71542: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Gen Fib Nef quot
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Gen Fib Nef quot Equiv smul 2249a5d71542 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Gen Fib Nef quot Equiv smul 2249a5d71542 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PGenFibNef.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PGenFibNef.lean#L39-L48

import Mathlib
import Definitions.hex_95.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreExtra
import Definitions.hex_e1.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGenFibNef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing blockWeight IsMultiHomog IsMultiProjPrime gradedPiece hilbFn intNum
  genFib)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.GenFibNef
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {F₁ F₂ : Type} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂)
omit [Fintype K] [DecidableEq K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GenFibNef_quotEquiv_smul_2249a5d71542 (P : Ideal (MRing ι F₁)) (r : F₁) (x : MRing ι F₁ ⧸ P) :
    quotEquiv e P (r • x) = e r • quotEquiv e P x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«GenFibNef».«quotEquiv_smul» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GenFibNef_quotEquiv_smul_2249a5d71542
