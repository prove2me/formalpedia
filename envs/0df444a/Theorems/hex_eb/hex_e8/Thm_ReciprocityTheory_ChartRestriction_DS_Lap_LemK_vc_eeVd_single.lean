-- Prove2me | Theorems.hex_eb.hex_e8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vc_eeVd_single
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vc_eeVd_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:42:14.392027+00:00
-- url     : https://prove2.me/theorems/ebe8e662-98b8-5731-a3ae-7eb40ef94d7e
-- title:
--   Lem K: vc ee Vd single
-- statement:
--   The Lem K construction uses the vc ee Vd single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/VermaConeC.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/VermaConeC.lean#L45-L47

import Definitions.hex_bb.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaConeB
import Definitions.hex_ff.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CasimirTensVd
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_53.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaConeC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vc_eeVd_single (E : Fin n → Fin n → Module.End ℂ M) (t e : Fin n) (m : M) :
    eeVd E (Pi.single t m) e = -E e t m := by sorry
