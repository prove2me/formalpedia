-- Prove2me | Theorems.hex_f3.hex_b8.Thm_GlobalTheory_HCChar_IsCartanSub_quotInt_eq
-- name    : GlobalTheory.HCChar.IsCartanSub.quotInt_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:05:45.91471+00:00
-- url     : https://prove2.me/theorems/f3b839c2-0d76-5f7b-aa74-752f2fe462ef
-- title:
--   Is Cartan Sub: quot Int eq
-- statement:
--   The Is Cartan Sub construction uses the quot Int eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/DiscreteSeriesCharacter.lean#L119-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/DiscreteSeriesCharacter.lean#L119-L125

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.Orb GlobalTheory.OpTrace
open GlobalTheory.AutomorphicL2Unitary (descend LeftInv mk measurable_mk)
open Formalism.REAL (UJ KG muK Jm)
open Formalism.QuantumDeterminants (IsHCParam IsCRepOn)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsDS UJset)
open GlobalTheory.FlagMeas (IsIsoFlag flagM)
open GlobalTheory.RealInd (IsIrrAdm IsIndModel IndModule Flag groupRep indFun leviOne mats)
open scoped ENNReal NNReal Topology
noncomputable section
open GlobalTheory GlobalTheory.HCChar
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.HCChar.IsCartanSub.quotInt_eq {T : Subgroup (UJ ε)} (h : IsCartanSub T) {t : UJ ε} (ht : t ∈ T)
    (hr : IsRegSS (ujMat ε t)) (dt : Measure T) [dt.IsHaarMeasure] {μ : Measure (UJ ε)} {f : UJ ε → ℂ} {c : ℂ}
    (hf : ∀ (ds : Measure (cent t)) [ds.IsHaarMeasure] [ds.IsMulRightInvariant], HasOrbInt μ t ds f c) :
    quotInt T dt μ (conjFn t f) = c := by sorry
