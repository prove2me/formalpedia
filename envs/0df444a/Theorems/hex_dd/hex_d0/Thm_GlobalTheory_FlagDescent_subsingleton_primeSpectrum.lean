-- Prove2me | Theorems.hex_dd.hex_d0.Thm_GlobalTheory_FlagDescent_subsingleton_primeSpectrum
-- name    : GlobalTheory.FlagDescent.subsingleton_primeSpectrum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:26:06.44058+00:00
-- url     : https://prove2.me/theorems/ddd0a6bb-a0f1-585b-a178-d5c3d7a52dfc
-- title:
--   Flag Descent: subsingleton prime Spectrum
-- statement:
--   The Flag Descent construction uses the subsingleton prime Spectrum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPointNumberFieldModel.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPointNumberFieldModel.lean#L13-L23

import Mathlib
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepLatZero
import Definitions.hex_fd.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointNumberFieldModel
import Theorems.hex_09.hex_64.Thm_GlobalTheory_ArtinKernel_subsingleton_primeSpectrum
import Theorems.hex_72.hex_45.Thm_GlobalTheory_UnifDifferential_subsingleton_primeSpectrum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.ShFam.Pad AlgebraicGeometry CategoryTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagDescent
open ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.FlagDescent.subsingleton_primeSpectrum {R : Type} [CommRing R] (h : ∀ x : R, IsUnit x ∨ IsNilpotent x) :
    Subsingleton (PrimeSpectrum R) := by sorry
