-- Prove2me | Theorems.hex_f5.hex_da.Thm_Formalism_MainNotions_N_Ln03_Pf_mapLocL_C_smul_cstD
-- name    : Formalism.MainNotions.N.Ln03.Pf.mapLocL_C_smul_cstD
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:38:18.241864+00:00
-- url     : https://prove2.me/theorems/f5dacfce-a9e4-58f1-8896-6163fec34939
-- title:
--   Pf: map Loc L C smul cst D
-- statement:
--   The Pf construction uses the map Loc L C smul cst D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfMapLocL.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfMapLocL.lean#L29-L37

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_ba.hex_44.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfMapLocL
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct
variable {LL Ks D D₂ : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
  [AddCommGroup D₂] [Module LL D₂]

theorem Formalism.MainNotions.N.Ln03.Pf.mapLocL_C_smul_cstD (x : LL) (d : D) :
    (HahnSeries.C (algebraMap LL Ks x) : HahnSeries ℤ Ks) • cstD (LL := LL) Ks d = cstD Ks (x • d) := by sorry
