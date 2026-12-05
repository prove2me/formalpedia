-- Prove2me | Theorems.hex_e9.hex_ba.Thm_PositivityTheory_CW_DerivativeContinuity_continuousOn_Dw
-- name    : PositivityTheory.CW.DerivativeContinuity.continuousOn_Dw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:53:50.578068+00:00
-- url     : https://prove2.me/theorems/e9bad34c-9c6b-5bf7-9153-de929f5a4407
-- title:
--   Derivative Continuity: continuous On Dw
-- statement:
--   The Derivative Continuity construction uses the continuous On Dw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/ZeroOnDense.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/ZeroOnDense.lean#L14-L19

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_cc.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasselmanWallachOfHyp
import Definitions.hex_30.hex_1d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_ZeroOnDense
import Theorems.hex_a2.hex_95.Thm_GlobalTheory_IrredAverage_continuousOn_Dw
import Theorems.hex_6e.hex_7d.Thm_GlobalTheory_TypeSum_Std_continuousOn_Dw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.CW
open PositivityTheory.CW.DerivativeContinuity
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mx n → (H →L[ℂ] H)}

theorem PositivityTheory.CW.DerivativeContinuity.continuousOn_Dw (hU : IsURepOn (UJset ε) σ) (hI : IsIrredOn (UJset ε) σ) {l : List (Mx n)}
    (hl : ∀ X ∈ l, X ∈ lieSet ε) {w : H} (hw : Sm ε σ w) :
    ContinuousOn (fun g => Dw σ l (σ g w)) (UJset ε) := by sorry
