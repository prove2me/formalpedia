-- Prove2me | Theorems.hex_dd.hex_0a.Thm_Formalism_L2_SG_Pf_Carrier_WtDet_prod_pval
-- name    : Formalism.L2.SG.Pf.Carrier.WtDet.prod_pval
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:54:03.045718+00:00
-- url     : https://prove2.me/theorems/dd0a55eb-9f32-5e3f-8ba7-3056adfab351
-- title:
--   Wt Det: prod pval
-- statement:
--   The Wt Det construction uses the prod pval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/NormLeadMinorOne.lean#L93-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/NormLeadMinorOne.lean#L93-L103

import Mathlib
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_a7.hex_dc.Def_Formalism_HermitianCurvature_StatementC
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_16.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormLeadMinorOne
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.WtDet
variable {N : ℕ}
variable {K : Type*} [Field K]
open Formalism.L2.SG.PtCell

theorem Formalism.L2.SG.Pf.Carrier.WtDet.prod_pval : ∀ (L : List (ℂ × ℕ)),
    ∏ i ∈ Finset.range (L.map Prod.snd).sum, ‖pval L i‖ = (L.map fun b => ‖b.1‖ ^ b.2).prod
  := by sorry
