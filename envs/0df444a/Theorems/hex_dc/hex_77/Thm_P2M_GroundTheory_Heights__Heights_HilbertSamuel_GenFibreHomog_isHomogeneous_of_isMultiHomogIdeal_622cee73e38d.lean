-- Prove2me | Theorems.hex_dc.hex_77.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_isHomogeneous_of_isMultiHomogIdeal_622cee73e38d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_isHomogeneous_of_isMultiHomogIdeal_622cee73e38d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:21:13.510581+00:00
-- url     : https://prove2.me/theorems/dc771f20-d70b-5a81-afc6-deafd9e83215
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Fibre Homog is Homogeneous of is Multi Homog Ideal 622cee73e38d: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Fibre Homog is Homogeneou
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Fibre Homog is Homogeneous of is Multi Homog Ideal 622cee73e38d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Fibre Homog is Homogeneous of is Multi Homog Ideal 622cee73e38d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenFibreHomog.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenFibreHomog.lean#L60-L68

import Mathlib
import Definitions.hex_ed.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenFibreHomog
import Definitions.hex_16.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenFibreHomog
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenFibreHomog
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
attribute [local instance] MvPolynomial.weightedGradedAlgebra
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_isHomogeneous_of_isMultiHomogIdeal_622cee73e38d {R : Type} [CommRing R] {I : Ideal (MvPolynomial (Σ k, ι k) R)}
    (h : NumbersDVR.IsMultiHomogIdeal I) :
    I.IsHomogeneous (weightedHomogeneousSubmodule R (NumbersDVR.blockWeight ι)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenFibreHomog».«isHomogeneous_of_isMultiHomogIdeal» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_isHomogeneous_of_isMultiHomogIdeal_622cee73e38d
