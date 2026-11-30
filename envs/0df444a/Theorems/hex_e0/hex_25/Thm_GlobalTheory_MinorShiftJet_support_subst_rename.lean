-- Prove2me | Theorems.hex_e0.hex_25.Thm_GlobalTheory_MinorShiftJet_support_subst_rename
-- name    : GlobalTheory.MinorShiftJet.support_subst_rename
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T20:05:37.688902+00:00
-- url     : https://prove2.me/theorems/e025483f-93b8-4650-b20a-090e04b61356
-- title:
--   Minor Shift Jet: support subst rename
-- statement:
--   The Minor Shift Jet construction uses the support subst rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/BlockOfNormalForm.lean#L86-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/BlockOfNormalForm.lean#L86-L101

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubstSame
import Definitions.hex_6c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BlockOfNormalForm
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
open Classical
open MvPowerSeries Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.MinorShiftJet
variable {K : Type} [Field K]

theorem GlobalTheory.MinorShiftJet.support_subst_rename {σ ι τ : Type} [Finite σ] [Finite ι] (f : ι → τ) (a : σ → MvPowerSeries ι K)
    (ha : ∀ s, constantCoeff (a s) = 0) (b : σ → MvPowerSeries τ K) (hb : ∀ s, b s = rename f (a s))
    (F : MvPowerSeries σ K) (m : τ →₀ ℕ) (h : coeff m (subst b F) ≠ 0) : ∀ x ∈ m.support, ∃ c, x = f c := by sorry
