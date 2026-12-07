-- Prove2me | Theorems.hex_f3.hex_13.Thm_GlobalTheory_EtaAn_wtA_wEt_eq_zero
-- name    : GlobalTheory.EtaAn.wtA_wEt_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:34:27.571233+00:00
-- url     : https://prove2.me/theorems/f313a15c-e84f-5689-a927-0ef41e3181c1
-- title:
--   Eta An: wt A w Et eq zero
-- statement:
--   The Eta An construction uses the wt A w Et eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/ExistsCuspFormFourClausesExplicitConstant.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/ExistsCuspFormFourClausesExplicitConstant.lean#L14-L16

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArch
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_22.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_EtaProductFormValuationBoundStatement
import Definitions.hex_a3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsProductCuspFormNeZeroArchSupNormBoundsStatement
import Definitions.hex_4f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsCuspFormFourClausesExplicitConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.EtaForm GlobalTheory.EtaAn
open GlobalTheory GlobalTheory.EtaAn

theorem GlobalTheory.EtaAn.wtA_wEt_eq_zero (D : D7) (j i : ℕ) : wtA (wEt D j i) = 0 := by sorry
