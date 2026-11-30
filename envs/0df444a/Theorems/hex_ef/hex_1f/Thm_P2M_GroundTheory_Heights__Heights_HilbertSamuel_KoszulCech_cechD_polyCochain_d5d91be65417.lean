-- Prove2me | Theorems.hex_ef.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCech_cechD_polyCochain_d5d91be65417
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCech_cechD_polyCochain_d5d91be65417
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:56:13.414138+00:00
-- url     : https://prove2.me/theorems/ef1f3f8b-9688-5ade-96b1-1fe41f8e566a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech cech D poly Cochain d5d91be65417: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech cech D poly Cochain d5d91be65417
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech cech D poly Cochain d5d91be65417 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech cech D poly Cochain d5d91be65417 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsKoszulCech.lean#L91-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsKoszulCech.lean#L91-L176

import Mathlib
import Definitions.hex_d9.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenKoszulStep
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open KoszulCech
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCech
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)]
  [∀ k, LinearOrder (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCech_cechD_polyCochain_d5d91be65417 (V : Ideal (MRingOver S ι)) (f : MRingOver S ι) :
    KH.cechD S ι (MRingOver S ι ⧸ V) 0 (polyCochain V f) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCech».«cechD_polyCochain» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCech_cechD_polyCochain_d5d91be65417
