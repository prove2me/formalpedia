-- Prove2me | Theorems.hex_df.hex_a9.Thm_Formalism_L2_SG_Pf_WFL_HNL_fix_of_span
-- name    : Formalism.L2.SG.Pf.WFL.HNL.fix_of_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:07:31.034832+00:00
-- url     : https://prove2.me/theorems/dfa921e4-6847-551c-94d9-52d4b0b3a39e
-- title:
--   HNL: fix of span
-- statement:
--   The HNL construction uses the fix of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WFLStepsLocHNProps.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WFLStepsLocHNProps.lean#L88-L92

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

theorem Formalism.L2.SG.Pf.WFL.HNL.fix_of_span {g : Matrix (Fin n) (Fin n) ℂ} (hge : ∀ a, g *ᵥ e a = e a) (a : ℕ) {x : Fin n → ℂ}
    (hx : x ∈ spanLt e a) : g *ᵥ x = x := by sorry
