-- Prove2me | Theorems.hex_ec.hex_7f.Thm_P2M_PositivityTheory_Rg_Rsw_L_LPosExt_uniq__2dc860b01660
-- name    : P2M_PositivityTheory_Rg_Rsw_L_LPosExt_uniq__2dc860b01660
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:55:51.00742+00:00
-- url     : https://prove2.me/theorems/ec7f8c85-d052-51fa-be6f-f9c175d137eb
-- title:
--   P2 M Positivity Theory Rg Rsw L LPos Ext uniq  2dc860b01660: P2 M Positivity Theory Rg Rsw L LPos Ext uniq  2dc860b01660
-- statement:
--   The P2 M Positivity Theory Rg Rsw L LPos Ext uniq  2dc860b01660 construction uses the P2 M Positivity Theory Rg Rsw L LPos Ext uniq  2dc860b01660 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LPosExtB.lean#L70-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LPosExtB.lean#L70-L76

import Definitions.hex_13.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LPosExtA
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Definitions.hex_a7.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LPosExtB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set MeasureTheory CompactlySupported
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LPosExt
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
variable [BorelSpace X]

theorem P2M_PositivityTheory_Rg_Rsw_L_LPosExt_uniq__2dc860b01660 [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] (A : Submodule ℂ (X → ℂ)) (hA : ∀ f ∈ A, Continuous f ∧ HasCompactSupport f)
    (hmul : ∀ f ∈ A, ∀ g ∈ A, f * g ∈ A) (hstar : ∀ f ∈ A, star f ∈ A)
    (hsep : ∀ x y, x ≠ y → ∃ f ∈ A, f x ≠ f y)
    (hbump : ∀ C, IsCompact C → ∃ f ∈ A, (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) ∧ ∀ x ∈ C, f x = 1)
    (ν ν' : Measure X) (hν : IsFiniteMeasureOnCompacts ν) (hν' : IsFiniteMeasureOnCompacts ν')
    (heq : ∀ f ∈ A, ∫ x, f x ∂ν = ∫ x, f x ∂ν') : ν = ν' := by sorry

alias «PositivityTheory».«Rg».«Rsw».«L».«LPosExt».«uniq'» := P2M_PositivityTheory_Rg_Rsw_L_LPosExt_uniq__2dc860b01660
