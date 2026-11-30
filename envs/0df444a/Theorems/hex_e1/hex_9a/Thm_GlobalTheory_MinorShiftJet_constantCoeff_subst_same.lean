-- Prove2me | Theorems.hex_e1.hex_9a.Thm_GlobalTheory_MinorShiftJet_constantCoeff_subst_same
-- name    : GlobalTheory.MinorShiftJet.constantCoeff_subst_same
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:13:35.443599+00:00
-- url     : https://prove2.me/theorems/e19a32ad-d1fd-5b00-8377-d89c93c57905
-- title:
--   Minor Shift Jet: constant Coeff subst same
-- statement:
--   The Minor Shift Jet construction uses the constant Coeff subst same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ConstantCoeffSubstSame.lean#L115-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ConstantCoeffSubstSame.lean#L115-L121

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubstSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MvPowerSeries Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.MinorShiftJet
variable {k : Type} [CommRing k]

theorem GlobalTheory.MinorShiftJet.constantCoeff_subst_same {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ k}
    (ha : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ k) :
    constantCoeff (subst a f) = constantCoeff f := by sorry
