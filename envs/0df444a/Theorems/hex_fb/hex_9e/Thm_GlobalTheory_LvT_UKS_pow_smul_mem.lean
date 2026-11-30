-- Prove2me | Theorems.hex_fb.hex_9e.Thm_GlobalTheory_LvT_UKS_pow_smul_mem
-- name    : GlobalTheory.LvT.UKS.pow_smul_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:28:48.550374+00:00
-- url     : https://prove2.me/theorems/fb9ef9e3-3d54-511d-a995-2ea07b81f7f3
-- title:
--   UKS: pow smul mem
-- statement:
--   The UKS construction uses the pow smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExtInOfValIn.lean#L87-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExtInOfValIn.lean#L87-L91

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_83.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemFormsIffExistsEquivariantExtensionStatement
import Definitions.hex_92.hex_af.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UopIsExtStatement
import Definitions.hex_c9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainTransitionIsExtKernelSum
import Definitions.hex_c0.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValueLatticeAddSubgroupSmulMoveLawsStatement
import Definitions.hex_29.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValBOfInc
import Definitions.hex_60.hex_97.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimePowSmulMemValueLatticeEraseStatement
import Definitions.hex_4f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExtInOfValIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.UKS
variable {D : D7} {u : D.what₂.Word} {X : Ch D u}
variable {i : ℕ} {M : PtModel X i} (Co : M.Coord)
variable {Co}

theorem GlobalTheory.LvT.UKS.pow_smul_mem (hC : Co.Ok) {w} (hw : OverT X w) {V p y} (hy : y ∈ Co.valB w V p) (n : ℕ) :
    ((X.A.T : ℂ) ^ n) • y ∈ Co.valB w V p := by sorry
