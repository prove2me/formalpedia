-- Prove2me | Theorems.hex_db.hex_ea.Thm_P2M_PI_UnitaryGroupMassFormula_IAT_le_locP__854eee098e02
-- name    : P2M_PI_UnitaryGroupMassFormula_IAT_le_locP__854eee098e02
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:02:55.504699+00:00
-- url     : https://prove2.me/theorems/dbea704a-c2c6-59f5-8b8e-955a1c40c03d
-- title:
--   P2 M PI Unitary Group Mass Formula IAT le loc P  854eee098e02: P2 M PI Unitary Group Mass Formula IAT le loc P  854eee098e02
-- statement:
--   The P2 M PI Unitary Group Mass Formula IAT le loc P  854eee098e02 construction uses the P2 M PI Unitary Group Mass Formula IAT le loc P  854eee098e02 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/IntInvOfLoc.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/IntInvOfLoc.lean#L14-L18

import Definitions.hex_e8.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_NatNotMemPv
import Definitions.hex_c6.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_RootOfUnityInt
import Definitions.hex_7c.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntInvOfLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Host Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.UG
variable {D : D7} {u : D.what₂.Word}

theorem P2M_PI_UnitaryGroupMassFormula_IAT_le_locP__854eee098e02 {E : Type} [Field E] [NumberField E] {n : ℕ} (P : Ideal (𝓞 E)) [P.IsPrime]
    (L : Submodule (𝓞 E) (Fin n → E)) : L ≤ Formalism.HermitianLatticesTheory.localization₂ P L := by sorry

alias «PI».«UnitaryGroupMassFormula».«IAT».«le_locP'» := P2M_PI_UnitaryGroupMassFormula_IAT_le_locP__854eee098e02
