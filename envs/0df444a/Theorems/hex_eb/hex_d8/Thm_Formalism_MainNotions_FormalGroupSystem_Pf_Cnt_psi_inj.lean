-- Prove2me | Theorems.hex_eb.hex_d8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_psi_inj
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.psi_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:46:13.711054+00:00
-- url     : https://prove2.me/theorems/ebd8b4a9-6aed-5c45-9007-c5351bf81c1a
-- title:
--   Cnt: psi inj
-- statement:
--   The Cnt construction uses the psi inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/IsLatticeBetween.lean#L77-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/IsLatticeBetween.lean#L77-L82

import Definitions.hex_90.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CountLoc
import Definitions.hex_3f.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IsLatticeBetween
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_23.hex_17.Thm_Formalism_TwoAdicCyclotomicDecomposition_psi_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {n : ℕ}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.psi_inj (hinj : Function.Injective (algebraMap W Qq)) (g : Matrix (Fin n) (Fin n) Qq) (hg : IsUnit g.det) :
    Function.Injective (psi (W := W) g) := by sorry
