-- Prove2me | Theorems.hex_df.hex_24.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_prod_X_pow_eq_monomial_13903ffb879f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_prod_X_pow_eq_monomial_13903ffb879f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:06:34.388707+00:00
-- url     : https://prove2.me/theorems/df24866b-308c-596d-b616-d114911c9b4d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree prod X pow eq monomial 13903ffb879f: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree prod X pow eq monomial 1390
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree prod X pow eq monomial 13903ffb879f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree prod X pow eq monomial 13903ffb879f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeDegree.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeDegree.lean#L37-L40

import Mathlib
import Definitions.hex_55.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullConeDegree
import Definitions.hex_ae.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageHilb
import Definitions.hex_7a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial BlockImageHilb
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullConeDegree
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [CharZero Ω]
omit [DecidableEq K] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_prod_X_pow_eq_monomial_13903ffb879f (a : K → ℕ) :
    (∏ k, MvPolynomial.X k ^ a k : MvPolynomial K Ω) = monomial (Finsupp.equivFunOnFinite.symm a) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullConeDegree».«prod_X_pow_eq_monomial» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_prod_X_pow_eq_monomial_13903ffb879f
