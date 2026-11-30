-- Prove2me | Theorems.hex_e8.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_map_da7e860fab50
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_map_da7e860fab50
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:06:29.835907+00:00
-- url     : https://prove2.me/theorems/e81f9afe-818a-59ab-9ad1-d9ced226aa36
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres homog map da7e860fab50: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres homog map da7e860fab50
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres homog map da7e860fab50 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres homog map da7e860fab50 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L77-L79

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {R : Type} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_map_da7e860fab50 {S : Type} [CommRing S] (φ : R →+* S) {f : MRingOver R ι} {a : K → ℕ}
    (hf : IsMultiHomog f a) : IsMultiHomog (MvPolynomial.map φ f) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenOnFibres».«homog_map» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_map_da7e860fab50
