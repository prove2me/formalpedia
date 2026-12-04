-- Prove2me | Theorems.hex_e6.hex_06.Thm_GlobalTheory_CompanionTheory_EisDens_fub
-- name    : GlobalTheory.CompanionTheory.EisDens.fub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:06:23.126464+00:00
-- url     : https://prove2.me/theorems/e606ba11-c3ed-5361-8a61-c53066c74c68
-- title:
--   Eis Dens: fub
-- statement:
--   The Eis Dens construction uses the fub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L212-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L212-L235

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_2a.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralLeOfMinor
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisDens
variable {X N : Type} [MeasurableSpace X] [MeasurableSpace N] {lam : Measure N} [SFinite lam]
  {k : N → X → ℂ}

theorem GlobalTheory.CompanionTheory.EisDens.fub (σ : Measure X) [SFinite σ] (g : N → ℂ) (f : X → ℂ) (hg : Integrable g lam)
    (hf : Integrable f σ) (hk : Measurable (Function.uncurry k)) (hk1 : ∀ x z, ‖k x z‖ ≤ 1) :
    ∫ x, g x * ∫ z, f z * k x z ∂σ ∂lam = ∫ z, f z * (∫ x, g x * k x z ∂lam) ∂σ := by sorry
