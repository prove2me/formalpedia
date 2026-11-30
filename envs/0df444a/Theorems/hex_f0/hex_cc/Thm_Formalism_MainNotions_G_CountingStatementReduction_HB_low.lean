-- Prove2me | Theorems.hex_f0.hex_cc.Thm_Formalism_MainNotions_G_CountingStatementReduction_HB_low
-- name    : Formalism.MainNotions.G.CountingStatementReduction.HB_low
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:31:14.67905+00:00
-- url     : https://prove2.me/theorems/f0cc14d5-7c2b-5bf8-8275-dde4e235d2e6
-- title:
--   Counting Statement Reduction: HB low
-- statement:
--   The Counting Statement Reduction construction uses the HB low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L414-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L414-L424

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A]
variable {r : ℕ}
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.HB_low {n : ℕ} {c : ℤ} {ka : Fin n → ℤ} {f : GLCoord O (n + 1)} (hf : f ∈ HB O n c ka) (γ : Aˣ)
    (v : Fin n → A) (b' : Matrix (Fin n) (Fin n) A) (u' : Fin n → Aˣ) (hlow : ∀ i j, i < j → b' i j = 0)
    (hdiag : ∀ i, b' i i = u' i) (W : Fin n → A) (Dm : Matrix (Fin n) (Fin n) A)
    (h2 : IsUnit (aeval (fun x : Fin (n + 1) × Fin (n + 1) => blk W Dm x.1 x.2) (genMat O (n + 1)).det))
    (h1 : IsUnit (aeval (fun x : Fin (n + 1) × Fin (n + 1) => (lowM (γ : A) v b' * blk W Dm) x.1 x.2)
      (genMat O (n + 1)).det)) :
    evalG (R := O) (lowM (γ : A) v b' * blk W Dm) h1 f =
      ((γ ^ c * ∏ i, u' i ^ ka i : Aˣ) : A) * evalG (R := O) (blk W Dm) h2 f := by sorry
