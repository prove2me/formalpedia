-- Prove2me | Theorems.hex_e5.hex_d6.Thm_Formalism_MainNotions_S_Inh_amp_locOk_nonempty
-- name    : Formalism.MainNotions.S.Inh.amp_locOk_nonempty
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:09:15.50194+00:00
-- url     : https://prove2.me/theorems/e5d64287-e61c-51cc-a231-deea4abfed0f
-- title:
--   Inh: amp loc Ok nonempty
-- statement:
--   The Inh construction uses the amp loc Ok nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L666-L689
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L666-L689

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB

theorem Formalism.MainNotions.S.Inh.amp_locOk_nonempty (D : D7) (Ch Cg : ℝ) (hCh : 0 ≤ Ch) (H : amp_HRepD D) :
    (∃ (L : LocBessel D.R.k D.R.rS) (b : ℝ), LocOk D Ch Cg L L.lam 1 b 1 ∧ L.u = L.u') ∧
    (∃ (L : LocBessel D.R.k D.R.rS) (b : ℝ), LocOk D Ch Cg L L.lam 1 b 1 ∧ L.u ≠ L.u') := by sorry
