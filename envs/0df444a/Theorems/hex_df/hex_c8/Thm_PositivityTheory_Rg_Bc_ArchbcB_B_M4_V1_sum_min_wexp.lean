-- Prove2me | Theorems.hex_df.hex_c8.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_V1_sum_min_wexp
-- name    : PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1.sum_min_wexp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:58:47.017484+00:00
-- url     : https://prove2.me/theorems/dfc8f555-4fa8-5ed1-8499-e0c262e3aa2c
-- title:
--   V1: sum min wexp
-- statement:
--   The V1 construction uses the sum min wexp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/InertDeltaFirstCaseEqPower.lean#L224-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/InertDeltaFirstCaseEqPower.lean#L224-L268

import Mathlib
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_84.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_InertDeltaFirstCaseEqPower
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
open PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1.sum_min_wexp (n a : ℕ) (ha : a ≤ n) (l : Fin (n / 2) → ℤ) (hl : ∀ k, 0 ≤ l k)
    (s : Finset (Fin (n / 2))) :
    ∑ i ∈ symIdx n (a % 2 = 1) s, ∑ j ∈ symIdx n ((n - a) % 2 = 1) sᶜ, min (wexp n l i) (wexp n l j) =
      vRes n a l s := by sorry
