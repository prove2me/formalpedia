-- Prove2me | Theorems.hex_e4.hex_ad.Thm_GlobalTheory_GLq_ResCuspProd_collapse_left
-- name    : GlobalTheory.GLq.ResCuspProd.collapse_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:06:09.679079+00:00
-- url     : https://prove2.me/theorems/e4ad9ebd-82f9-52b9-8bbe-6629518a1223
-- title:
--   Res Cusp Prod: collapse left
-- statement:
--   The Res Cusp Prod construction uses the collapse left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraRestrictionCuspidalProductSumSubset.lean#L184-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraRestrictionCuspidalProductSumSubset.lean#L184-L205

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_52.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MackeyFormulaHarishChandraRestrictionInductionStatement
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionTwoBlockCuspidalEqZeroStatement
import Definitions.hex_99.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionCuspidalProductSumSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.ResCuspProd
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.ResCuspProd.collapse_left {e a b : ℕ} (i c ei d : ℕ) (hi : i = 0) (hca : c = a) (hei : ei = e) (ρ : Gn g e → ℂ)
    {ι : Type} (s : Finset ι) (F G : ι → (n : ℕ) → Gn g n → ℂ) (hF : ∀ j n, IsClass (F j n))
    (x : Gn g a) (y : Gn g b) :
    hcT i c (fun y₁ y₃ => hcT ei d (fun y₂ y₄ => res i ei ρ y₁ y₂ * ∑ j ∈ s, F j c y₃ * G j d y₄) b y) a x =
      ∑ j ∈ s, F j a x * hc e d ρ (G j d) b y := by sorry
