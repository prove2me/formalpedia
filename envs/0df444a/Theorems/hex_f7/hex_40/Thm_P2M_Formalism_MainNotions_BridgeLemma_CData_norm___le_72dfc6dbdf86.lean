-- Prove2me | Theorems.hex_f7.hex_40.Thm_P2M_Formalism_MainNotions_BridgeLemma_CData_norm___le_72dfc6dbdf86
-- name    : P2M_Formalism_MainNotions_BridgeLemma_CData_norm___le_72dfc6dbdf86
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:23:13.714575+00:00
-- url     : https://prove2.me/theorems/f7406c98-0351-4bbb-9129-cee7c6dfea74
-- title:
--   P2 M Formalism Main Notions Bridge Lemma CData norm   le 72dfc6dbdf86: P2 M Formalism Main Notions Bridge Lemma CData norm   le 72dfc6dbdf86
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma CData norm   le 72dfc6dbdf86 construction uses the P2 M Formalism Main Notions Bridge Lemma CData norm   le 72dfc6dbdf86 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L582-L604
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L582-L604

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
open Formalism.MainNotions.BridgeLemma.CData
variable (X : CData)

theorem P2M_Formalism_MainNotions_BridgeLemma_CData_norm___le_72dfc6dbdf86 (D : Formalism.BasicNotions.D7) (hdec : DiscreteSeriesDecayBound D) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) (h1 : X.GapAboveThreeHalvesPower)
    (hE : X.LowProj) {q₀ : ℕ} (hq : ∀ v, q0At X.I v = q₀) (y : X.I.GA) :
    ‖X.φ y‖ ≤ fdegAll X.I X.σ X.w * (X.e 1).re *
      ∏ v, Real.exp (-(Formalism.HermitianLatticeCounting.S7.decExp X.h q₀ (cartanDistance (X.I.ε v) (y.1 v)))) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma».«CData».«norm_φ_le» := P2M_Formalism_MainNotions_BridgeLemma_CData_norm___le_72dfc6dbdf86
