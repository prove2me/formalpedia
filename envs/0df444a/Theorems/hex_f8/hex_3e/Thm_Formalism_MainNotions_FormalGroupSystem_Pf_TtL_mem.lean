-- Prove2me | Theorems.hex_f8.hex_3e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtL_mem
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.TtL_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:25:55.527192+00:00
-- url     : https://prove2.me/theorems/f83ee302-f286-5321-91fb-23f627c67709
-- title:
--   Pf: Tt L mem
-- statement:
--   The Pf construction uses the Tt L mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean#L92-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean#L92-L169

import Definitions.hex_d7.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InLatCSmulC
import Definitions.hex_fa.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelSumOfClassData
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
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable {X}
variable (X)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.TtL_mem (J : ℕ) (i0 : X.Pl → ℕ) (c' : X.Lv.comp J) (T : Submodule X.G.O (X.Pj J).Xsp) (F : X.Fm J) :
    ∀ (vs : List X.Pl), vs.Nodup → ∀ (a : X.G.Kf) (Lc : (X.Pj J).Tup),
      (∀ L'', ERel X J (fun v => if v ∈ vs then i0 v else 0) L'' Lc →
        (a * (vs.map (pN X J i0)).prod) • F c' L'' ∈ T) →
      a • TtL X J i0 vs F c' Lc ∈ T := by sorry
