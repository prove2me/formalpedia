-- Prove2me | Theorems.hex_dc.hex_c8.Thm_Formalism_MainNotions_G_CountingStatementReduction_HB_of_universal
-- name    : Formalism.MainNotions.G.CountingStatementReduction.HB_of_universal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:32:40.70115+00:00
-- url     : https://prove2.me/theorems/dcc8fa2e-6c81-5468-a246-138389b19d2d
-- title:
--   Counting Statement Reduction: HB of universal
-- statement:
--   The Counting Statement Reduction construction uses the HB of universal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L788-L829
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L788-L829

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
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.HB_of_universal (O : Type) [CommRing O] [IsDomain O] (r : ℕ) (c : ℤ) (ka : Fin r → ℤ)
    (f₁ : GLCoord O (r + 1))
    (hG0 : IsUnit (aeval (fun x : Fin (r + 1) × Fin (r + 1) => G0 O (r + 1) x.1 x.2) (genMat O (r + 1)).det))
    (hBG0 : IsUnit (aeval (fun x : Fin (r + 1) × Fin (r + 1) => (B0 O (r + 1) * G0 O (r + 1)) x.1 x.2)
      (genMat O (r + 1)).det))
    (hE : evalG (R := O) (B0 O (r + 1) * G0 O (r + 1)) hBG0 f₁ =
      (chiB c ka (fun i => (lower_triangular_base_diag_isUnit O (r + 1) i).unit) : UA O (r + 1)) * evalG (R := O) (G0 O (r + 1)) hG0 f₁) :
    f₁ ∈ HB O r c ka := by sorry
