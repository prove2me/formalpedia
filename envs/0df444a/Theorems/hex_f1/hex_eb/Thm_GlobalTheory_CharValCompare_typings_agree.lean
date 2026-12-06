-- Prove2me | Theorems.hex_f1.hex_eb.Thm_GlobalTheory_CharValCompare_typings_agree
-- name    : GlobalTheory.CharValCompare.typings_agree
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:16:34.458477+00:00
-- url     : https://prove2.me/theorems/f1eb3934-dc9e-5a8a-aca6-860bf0799953
-- title:
--   Char Val Compare: typings agree
-- statement:
--   The Char Val Compare construction uses the typings agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormOneDetIdealTransportedLattice.lean#L577-L593
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormOneDetIdealTransportedLattice.lean#L577-L593

import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.CharValCompare.typings_agree :
    (∀ (Z : Dat) (D : D7) (s : Seam D Z.X) (χ : TaylorLogMetric.IdE D → ℂ) (u : Z.Pr.Word), Z.Ok → s.Ok → TaylorLogMetric.IsChi D χ → CharacterValuation.ChiInK s χ →
      (CharacterValuation.PartA Z s χ u ↔ ScalarCharacterTwist.PartA s χ u) ∧
      ∀ (sel : HeightOneSpectrum (𝓞 Z.X.F) → HeightOneSpectrum (𝓞 Z.X.E)) (S : Set ℕ) (mu : Tup Z.X.F Z.X.E Z.X.K S)
        (cst : LocCst Z.X (rowSG Z.Pr sel mu)),
        ((CharacterValuation.UnramOver (mu : Chr Z.X.F Z.X.E Z.X.K) (Z.Pr.T u) ∧ ∀ k, CharacterValuation.UnramOver (mu : Chr Z.X.F Z.X.E Z.X.K) (Z.Pr.g k)) ↔
          ScalarCharacterTwist.UnrTG mu u) ∧
        ((∀ w : HeightOneSpectrum (𝓞 Z.X.K), ((Z.Pr.T u : ℕ) : 𝓞 Z.X.K) ∈ w.asIdeal →
          CharacterValuation.PartBChi Z s χ u w ∧ ∀ i : Fin Z.R.m, CharacterValuation.PartBMu Z s χ sel mu cst u w i.1) ↔
          ScalarCharacterTwist.PartB s χ sel mu cst u ∧ ScalarCharacterTwist.PartBStd s χ sel mu cst u) ∧
        ((∀ w : HeightOneSpectrum (𝓞 Z.X.K), ((Z.Pr.T u : ℕ) : 𝓞 Z.X.K) ∈ w.asIdeal →
          ∀ i : Fin Z.R.m, CharacterValuation.PartC Z s χ sel mu cst u w i) ↔ ScalarCharacterTwist.PartC s χ sel mu cst u) ∧
        ((∀ i : Fin Z.R.m, CharacterValuation.PartD Z s χ sel mu cst i.1) ↔ ScalarCharacterTwist.PartD s χ sel mu cst)) ∧
    (CharacterValuation.CharValAtT ↔ CharValuationsInK) ∧ (ScalarCharacterTwist.CharValuations → CharacterValuation.CharValAtT) := by sorry
