-- Prove2me | Theorems.hex_e0.hex_10.Thm_Formalism_L2_SG_Pf_Carrier_WtDet_norm_det_sub_mono
-- name    : Formalism.L2.SG.Pf.Carrier.WtDet.norm_det_sub_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:32:25.079127+00:00
-- url     : https://prove2.me/theorems/e01053f4-3dbc-5bb8-b170-b0e3bee1a0db
-- title:
--   Wt Det: norm det sub mono
-- statement:
--   The Wt Det construction uses the norm det sub mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/NormLeadMinorOne.lean#L33-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/NormLeadMinorOne.lean#L33-L46

import Mathlib
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_a7.hex_dc.Def_Formalism_HermitianCurvature_StatementC
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_16.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormLeadMinorOne
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono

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

theorem Formalism.L2.SG.Pf.Carrier.WtDet.norm_det_sub_mono (π : Fin N → Fin N) (hπ : ∀ a, π (π a) = a) (c : Fin N → ℂ) {l : ℕ} (hl : l ≤ N)
    (hπl : ∀ a : Fin N, a.val < l → (π a).val < l) :
    ‖((Formalism.L2.SG.PtCell.mono π c).submatrix (Fin.castLE hl) (Fin.castLE hl)).det‖ =
      ∏ a : Fin l, ‖c (Fin.castLE hl a)‖ := by sorry
