-- Prove2me | Theorems.hex_dd.hex_c1.Thm_PI_UnitaryGroupMassFormula_InSRelevantW_fvec_succ_image_mem
-- name    : PI.UnitaryGroupMassFormula.InSRelevantW.fvec_succ_image_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:57:26.738771+00:00
-- url     : https://prove2.me/theorems/ddc1ed92-f5eb-5dbc-aa94-46540026960b
-- title:
--   In SRelevant W: fvec succ image mem
-- statement:
--   The In SRelevant W construction uses the fvec succ image mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelevantCarrierNonempty/InSCarrierNonempty.lean#L103-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelevantCarrierNonempty/InSCarrierNonempty.lean#L103-L120

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_aa.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelevantCarrierNonempty_InSCarrierNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InSRelevantW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.UnitaryGroupMassFormula.InSRelevantW.fvec_succ_image_mem {T : E} {G : FlagG S r T} {Y : S.V →ₗ[E] S.V} (hY : Y ∈ G.LieN) (i : Fin r) :
    Y (G.fvec i.succ) ∈ G.Xa (i.val + 1) := by sorry
