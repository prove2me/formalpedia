-- Prove2me | Theorems.hex_f2.hex_01.Thm_GlobalTheory_WeilDeligne_exists_pow_normV_resPow
-- name    : GlobalTheory.WeilDeligne.exists_pow_normV_resPow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:04:50.52234+00:00
-- url     : https://prove2.me/theorems/f2011fe3-5d8e-45aa-b910-45c19b00acf6
-- title:
--   Weil Deligne: exists pow norm V res Pow
-- statement:
--   The Weil Deligne construction uses the exists pow norm V res Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DecompositionElementFrobeniusPower.lean#L24-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DecompositionElementFrobeniusPower.lean#L24-L144

import Mathlib
import Definitions.hex_5f.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsNotCongPow
import Definitions.hex_0d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecompositionElementFrobeniusPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
noncomputable section
open GlobalTheory.WeilDeligne Pointwise
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem GlobalTheory.WeilDeligne.exists_pow_normV_resPow (E Ω : Type) [Field E] [NumberField E] [Field Ω]
    [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) :
    IsPlaceOver A w → ∀ (L : IntermediateField E Ω), FiniteDimensional E L → ∀ g : G E Ω,
      g ∈ Dec (F := E) A → ∃ k : ℕ, ∀ x ∈ L, IsIntegral ℤ x →
        A.valuation ((g x) ^ (normV w ^ k) - x) < 1 := by sorry
