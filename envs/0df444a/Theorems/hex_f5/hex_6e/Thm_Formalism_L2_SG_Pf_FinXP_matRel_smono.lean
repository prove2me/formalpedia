-- Prove2me | Theorems.hex_f5.hex_6e.Thm_Formalism_L2_SG_Pf_FinXP_matRel_smono
-- name    : Formalism.L2.SG.Pf.FinXP.matRel_smono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:33:08.592124+00:00
-- url     : https://prove2.me/theorems/f56e08d6-ae8c-5ef3-a35c-158f50492798
-- title:
--   Fin XP: mat Rel smono
-- statement:
--   The Fin XP construction uses the mat Rel smono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AtPtRel.lean#L42-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AtPtRel.lean#L42-L120

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_5f.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellInv
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
import Definitions.hex_34.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellFin
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_22.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AtPtRel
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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BridgeLemma
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
variable {K : Type} [Field K] [StarRing K] {n : ℕ}

theorem Formalism.L2.SG.Pf.FinXP.matRel_smono (π : Fin n → Fin n) (hπ : ∀ a, π (π a) = a) (c ε : Fin n → K) (hc : ∀ a, c a ≠ 0)
    (hε : ∀ a, ε a ≠ 0) (hεs : ∀ (y : Fin n) (h : y.val + 1 < n), ε ⟨y.val + 1, h⟩ = -ε y)
    (hP : ∀ (y : Fin n) (h : y.val + 1 < n),
      ((π ⟨y.val + 1, h⟩).val + 1 = (π y).val ∧ c ⟨y.val + 1, h⟩ = c y) ∨ (π y).val < (π ⟨y.val + 1, h⟩).val) :
    MatRel (smono π c ε) := by sorry
