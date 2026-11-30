-- Prove2me | Theorems.hex_df.hex_25.Thm_P2M_ChowFormHeightComparison__CF_A_exists_homog_22246d59d779
-- name    : P2M_ChowFormHeightComparison__CF_A_exists_homog_22246d59d779
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:52:24.695059+00:00
-- url     : https://prove2.me/theorems/df257c52-2b54-4cbf-bf55-dded2c0593d8
-- title:
--   P2 M Chow Form Height Comparison  CF A exists homog 22246d59d779: P2 M Chow Form Height Comparison  CF A exists homog 22246d59d779
-- statement:
--   The P2 M Chow Form Height Comparison  CF A exists homog 22246d59d779 construction uses the P2 M Chow Form Height Comparison  CF A exists homog 22246d59d779 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L82-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L82-L92

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)
variable {c t}
variable {k : Fin m}

theorem P2M_ChowFormHeightComparison__CF_A_exists_homog_22246d59d779 (hk : t k = 1) (g : MvPolynomial (Fin m) R) {N : ℕ} (hN : g.totalDegree ≤ N) :
    ∃ G : MvPolynomial (Fin m) R, G.IsHomogeneous N ∧ eval₂Hom c t G = eval₂Hom c t g ∧
      ∀ W : Ideal (MvPolynomial (Fin m) R), IsHomogIdeal W → g ∈ W → G ∈ W := by sorry

alias «ChowFormHeightComparison₂».«CF».«A».«exists_homog» := P2M_ChowFormHeightComparison__CF_A_exists_homog_22246d59d779
