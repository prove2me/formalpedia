-- Prove2me | Theorems.hex_ec.hex_fd.Thm_WlocSk_HM_Em_mul_out
-- name    : WlocSk.HM.Em_mul_out
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:40:18.669468+00:00
-- url     : https://prove2.me/theorems/ecfdb5b5-57ed-5e43-9837-cab00bbf5079
-- title:
--   HM: Em mul out
-- statement:
--   The HM construction uses the Em mul out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NotMidCases.lean#L110-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NotMidCases.lean#L110-L117

import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NotMidCases
import Theorems.hex_51.hex_86.Thm_Formalism_FourierDecayAlt_P_B2x3_Em_mul_out

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Topology
open scoped ComplexConjugate ENNReal NNReal
open WlocSk WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}

theorem WlocSk.HM.Em_mul_out {X : Type*} (A : Matrix (Fin (k + 1)) X ℂ) (i : Fin (2 * r + k + 1)) (x : X) (hi : ¬ mid k r i) :
    (Em k r * A) i x = 0 := by sorry
