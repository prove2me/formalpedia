-- Prove2me | Theorems.hex_f4.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_pow_c944d48f862c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_pow_c944d48f862c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:21:23.266974+00:00
-- url     : https://prove2.me/theorems/f497cc27-ebb4-55b0-bca7-a2ebd6a4257e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres homog pow c944d48f862c: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres homog pow c944d48f862c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres homog pow c944d48f862c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres homog pow c944d48f862c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L69-L75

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_pow_c944d48f862c {f : MRingOver R ι} {a : K → ℕ} (hf : IsMultiHomog f a) (n : ℕ) :
    IsMultiHomog (f ^ n) (n • a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenOnFibres».«homog_pow» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_pow_c944d48f862c
