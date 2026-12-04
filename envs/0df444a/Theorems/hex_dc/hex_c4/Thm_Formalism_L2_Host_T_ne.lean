-- Prove2me | Theorems.hex_dc.hex_c4.Thm_Formalism_L2_Host_T_ne
-- name    : Formalism.L2.Host.T_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:33:09.663156+00:00
-- url     : https://prove2.me/theorems/dcc4e45b-d5eb-5055-9ae7-3e142206c0c2
-- title:
--   Host: T ne
-- statement:
--   The Host construction uses the T ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/UnramT.lean#L50-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/UnramT.lean#L50-L61

import Definitions.hex_1f.hex_64.Def_Formalism_LocalToGlobal_UnitaryNorms_RamificationIdxEqOneOfNotDvd
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
import Definitions.hex_33.hex_86.Def_Formalism_LocalToGlobal_UnitaryNorms_UnramT
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.L2.Forms
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.Host.T_ne (A : AtTTied u) (v : (D.mem u).A.vT) :
    ¬ (D.mem u).A.T ∣ D.host.condN := by sorry
