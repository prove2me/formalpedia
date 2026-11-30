-- Prove2me | Theorems.hex_fd.hex_50.Thm_GlobalTheory_BK_AhatEq_derAl_incl
-- name    : GlobalTheory.BK.AhatEq.derAl_incl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:57:52.202993+00:00
-- url     : https://prove2.me/theorems/fd501877-22df-41b5-92e8-61f2339ecaa8
-- title:
--   Ahat Eq: der Al incl
-- statement:
--   The Ahat Eq construction uses the der Al incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffTaylor.lean#L208-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffTaylor.lean#L208-L211

import Mathlib
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Definitions.hex_15.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffTaylor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BK PowerSeries Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.AhatEq
variable (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] (l e : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K]

theorem GlobalTheory.BK.AhatEq.derAl_incl (g : Polynomial K) :
    derAl O K l (incl O K l g) = incl O K l (Polynomial.derivative g) := by sorry
