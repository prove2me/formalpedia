-- Prove2me | Theorems.hex_e3.hex_79.Thm_PI_RootUnitModP_W_order_mem_pow
-- name    : PI.RootUnitModP.W.order_mem_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:35:02.25082+00:00
-- url     : https://prove2.me/theorems/e379a995-f690-4c8b-a96d-309f9bd3e1bc
-- title:
--   W: order mem pow
-- statement:
--   The W construction uses the order mem pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootsOfUnityModPrime/RootUnitModPMain.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootsOfUnityModPrime/RootUnitModPMain.lean#L15-L31

import Mathlib
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
import Definitions.hex_8a.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootsOfUnityModPrime_RootUnitModPMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.RootUnitModP PI.RootUnitModP.W
open NumberField IsDedekindDomain

theorem PI.RootUnitModP.W.order_mem_pow {R : Type*} [CommRing R] [IsDomain R] (P : Ideal R) {q : ℕ} (hq : 1 ≤ q)
    {η : R} (hη : IsPrimitiveRoot η q) (hP : η - 1 ∈ P) : (q : R) ∈ P ^ (q - 1) := by sorry
