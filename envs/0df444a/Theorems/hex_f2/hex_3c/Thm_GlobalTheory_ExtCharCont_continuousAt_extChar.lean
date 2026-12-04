-- Prove2me | Theorems.hex_f2.hex_3c.Thm_GlobalTheory_ExtCharCont_continuousAt_extChar
-- name    : GlobalTheory.ExtCharCont.continuousAt_extChar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:19:20.492177+00:00
-- url     : https://prove2.me/theorems/f23c2946-a44b-5872-b944-53733d38048d
-- title:
--   Ext Char Cont: continuous At ext Char
-- statement:
--   The Ext Char Cont construction uses the continuous At ext Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousAtDetRootOne.lean#L112-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousAtDetRootOne.lean#L112-L123

import Mathlib
import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
import Definitions.hex_c7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocal
import Definitions.hex_b6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousAtDetRootOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.OpTrace GlobalTheory.HCChar GlobalTheory.SUChar
open GlobalTheory.Orb (ujMat ujRep CcMat IsCharFn IsRegSS)
open GlobalTheory.DSSU (SUJ SUset Ext)
open GlobalTheory.SqIntSU (scalarMul circleHaar unitScalar)
noncomputable section
open GlobalTheory GlobalTheory.ExtCharCont
open GlobalTheory.ExtChar Polynomial
variable {n : ℕ} (ε : Fin n → Bool)
variable [NeZero n]

theorem GlobalTheory.ExtCharCont.continuousAt_extChar : ∀ (n : ℕ) [NeZero n] (ε : Fin n → Bool) (m : ℤ) (Θ' : SUJ ε → ℂ), (∀ g : SUJ ε, IsRegSS (suMat ε g) → ContinuousAt Θ' g) → ∀ s : UJ ε, IsRegSS (ujMat ε s) → ContinuousAt (GlobalTheory.ExtChar.extChar ε m Θ') s := by sorry
