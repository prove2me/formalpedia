-- Prove2me | Theorems.hex_f4.hex_64.Thm_UpperTheory_V_AlgebraTools_qRegAt_mvPowerSeries
-- name    : UpperTheory.V.AlgebraTools.qRegAt_mvPowerSeries
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:18:08.628648+00:00
-- url     : https://prove2.me/theorems/f4641f43-2879-4579-a89a-dcb70431ae65
-- title:
--   Algebra Tools: q Reg At mv Power Series
-- statement:
--   The Algebra Tools construction uses the q Reg At mv Power Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/QRegPS.lean#L71-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/QRegPS.lean#L71-L98

import Mathlib
import Definitions.hex_f3.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UltraDefs
import Definitions.hex_cd.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemSpanVariable
import Definitions.hex_ec.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_QRegPS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter UpperTheory.V.AlgebraTools
open scoped TensorProduct

theorem UpperTheory.V.AlgebraTools.qRegAt_mvPowerSeries :
    ∀ (Λ σ : Type) [CommRing Λ] [Finite σ] (I : Ideal Λ) (a : ℕ),
      QRegAt (MvPowerSeries σ Λ) (MvPowerSeries.X : σ → MvPowerSeries σ Λ) (I.map (MvPowerSeries.C : Λ →+* MvPowerSeries σ Λ)) a := by sorry
