-- Prove2me | Theorems.hex_fb.hex_0c.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_hA_sum_right
-- name    : Formalism.L2.SG.Pf.NormSteps.LeviFramePf.lf_hA_sum_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:07:08.683833+00:00
-- url     : https://prove2.me/theorems/fb0ceb6e-c27f-5493-be43-d5c643e130ec
-- title:
--   Levi Frame Pf: lf h A sum right
-- statement:
--   The Levi Frame Pf construction uses the lf h A sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsLeviFrame.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsLeviFrame.lean#L74-L80

import Mathlib
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_e4.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NormSteps.LeviFramePf
open Formalism.L2.SG.Pf.unitaryCongruence
variable (I : AutInst) (g : ℕ)

theorem Formalism.L2.SG.Pf.NormSteps.LeviFramePf.lf_hA_sum_right (u : VA I) {ι : Type} (s : Finset ι) (f : ι → VA I) :
    hA I u (∑ k ∈ s, f k) = ∑ k ∈ s, hA I u (f k) := by sorry
