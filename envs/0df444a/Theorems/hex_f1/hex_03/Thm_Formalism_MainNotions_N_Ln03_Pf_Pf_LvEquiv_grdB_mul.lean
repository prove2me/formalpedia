-- Prove2me | Theorems.hex_f1.hex_03.Thm_Formalism_MainNotions_N_Ln03_Pf_Pf_LvEquiv_grdB_mul
-- name    : Formalism.MainNotions.N.Ln03.Pf.Pf_LvEquiv_grdB_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:28:25.850636+00:00
-- url     : https://prove2.me/theorems/f103bf6c-767c-5d25-ad17-6cd0d14dcaf6
-- title:
--   Pf: Pf Lv Equiv grd B mul
-- statement:
--   The Pf construction uses the Pf Lv Equiv grd B mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvEquiv.lean#L20-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvEquiv.lean#L20-L47

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_41.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {LL Ks : Type} [Field LL] [CommRing Ks] [Algebra LL Ks]

theorem Formalism.MainNotions.N.Ln03.Pf.Pf_LvEquiv_grdB_mul (τ : Ks ≃ₐ[LL] Ks) (a : LLˣ) (x y : HahnSeries ℤ Ks) :
    grdB τ a (x * y) = grdB τ a x * grdB τ a y := by sorry
