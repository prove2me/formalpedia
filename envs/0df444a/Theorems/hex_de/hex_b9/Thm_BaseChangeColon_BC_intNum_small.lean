-- Prove2me | Theorems.hex_de.hex_b9.Thm_BaseChangeColon_BC_intNum_small
-- name    : BaseChangeColon.BC.intNum_small
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:28:10.506801+00:00
-- url     : https://prove2.me/theorems/deb96265-ea57-43a2-a755-93bc55d52f8b
-- title:
--   BC: int Num small
-- statement:
--   The BC construction uses the int Num small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/OfIdealCycleNe.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/OfIdealCycleNe.lean#L45-L50

import Mathlib
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_fa.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialQuotDim
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_5f.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PLocCyclePos
import Definitions.hex_b1.hex_f0.Def_Development_WeilBound_CoreStatements_IdealCycleValues_OfIdealCycleNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BaseChangeColon BaseChangeColon.BC
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem BaseChangeColon.BC.intNum_small {F : Type} [Field F] {d : ℕ} {I : Ideal (MRing ι F)} (hI : IsMultiHomogIdeal I)
    (hd : ringKrullDim (MRing ι F ⧸ I) < ((d + Fintype.card K : ℕ) : WithBot ℕ∞))
    (bs : Fin d → K → ℤ) : intNum F I bs = 0 := by sorry
