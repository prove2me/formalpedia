-- Prove2me | Theorems.hex_e4.hex_9c.Thm_PI_HodgeOfFon_W_Triv_one_not_mem_fil_one
-- name    : PI.HodgeOfFon.W.Triv.one_not_mem_fil_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:00:06.769811+00:00
-- url     : https://prove2.me/theorems/e49c2583-0a51-4d0a-94a3-ffbc76862484
-- title:
--   Triv: one not mem fil one
-- statement:
--   The Triv construction uses the one not mem fil one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HodgeFontaineExactness/OneNotMemFilOne.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HodgeFontaineExactness/OneNotMemFilOne.lean#L17-L21

import Mathlib
import Definitions.hex_5c.hex_03.Def_Formalism_PeriodIntegrals_HodgeOfFon
import Definitions.hex_eb.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HodgeFontaineExactness_OneNotMemFilOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.HodgeOfFon PI.HodgeOfFon.W PI.HodgeOfFon.W.Triv
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Module TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)

theorem PI.HodgeOfFon.W.Triv.one_not_mem_fil_one : (1 : BdR) ∉ PD.Fil 1 := by sorry
