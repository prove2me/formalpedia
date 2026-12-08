-- Prove2me | Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_ColumnSystems_Pf_srcHalf1_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.srcHalf1_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T01:56:30.963292+00:00
-- url     : https://prove2.me/theorems/ea6e7bb9-3b4a-5dac-a5ed-1b1d983dfe4c
-- title:
--   Pf: src Half1 of
-- statement:
--   The Pf construction uses the src Half1 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/PairedLiftAtOfIdentity.lean#L85-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/PairedLiftAtOfIdentity.lean#L85-L161

import Definitions.hex_5d.hex_19.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Beyond44OfRestRawTail
import Definitions.hex_d0.hex_b9.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_TestFlat
import Definitions.hex_ad.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SegFormZeroRight
import Definitions.hex_e7.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PairedLiftAtOfIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.srcHalf1_of {C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc H : ℝ} (hCm : 13 ≤ Cm) (hCt : 30 ≤ Ct)
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 H X)
    (h44 : CoarseMultiplicityAtIdentity C0 CYb Cde Ck CD Cb CE1 CE2 Cc) (hM : MonoAt) (hP : PlaneAt) (hI : SymIntAt C0 CE1 CE2) :
    SrcHalfAt1 C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc := by sorry
