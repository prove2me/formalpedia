-- Prove2me | Theorems.hex_e0.hex_8b.Thm_Formalism_L2_SG_Pf_WFL_HNL_conj_sub_one_mulVec
-- name    : Formalism.L2.SG.Pf.WFL.HNL.conj_sub_one_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:07:30.326255+00:00
-- url     : https://prove2.me/theorems/e08b6891-3646-5ad2-85ab-7611cc798b46
-- title:
--   HNL: conj sub one mul Vec
-- statement:
--   The HNL construction uses the conj sub one mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WFLStepsLocHNProps.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WFLStepsLocHNProps.lean#L94-L96

import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.SG.HidaSetting Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf.WFL.HNL
variable {n r : ℕ} {ε : Fin n → Bool} {e : Fin r → Fin n → ℂ} {z : Fin n → ℂ}

theorem Formalism.L2.SG.Pf.WFL.HNL.conj_sub_one_mulVec {H M Hi : Matrix (Fin n) (Fin n) ℂ} (h : H * Hi = 1) (v : Fin n → ℂ) :
    (H * M * Hi - 1) *ᵥ v = H *ᵥ ((M - 1) *ᵥ (Hi *ᵥ v)) := by sorry
