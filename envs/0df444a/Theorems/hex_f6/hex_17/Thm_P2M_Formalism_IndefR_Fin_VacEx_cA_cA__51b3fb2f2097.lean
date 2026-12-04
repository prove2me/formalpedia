-- Prove2me | Theorems.hex_f6.hex_17.Thm_P2M_Formalism_IndefR_Fin_VacEx_cA_cA__51b3fb2f2097
-- name    : P2M_Formalism_IndefR_Fin_VacEx_cA_cA__51b3fb2f2097
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:21:04.860033+00:00
-- url     : https://prove2.me/theorems/f6172963-b70c-5037-b345-f2b0f37097b8
-- title:
--   P2 M Formalism Indef R Fin Vac Ex c A c A  51b3fb2f2097: P2 M Formalism Indef R Fin Vac Ex c A c A  51b3fb2f2097
-- statement:
--   The P2 M Formalism Indef R Fin Vac Ex c A c A  51b3fb2f2097 construction uses the P2 M Formalism Indef R Fin Vac Ex c A c A  51b3fb2f2097 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/VacExA.lean#L174-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/VacExA.lean#L174-L183

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 400000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.VacEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D)

theorem P2M_Formalism_IndefR_Fin_VacEx_cA_cA__51b3fb2f2097 (z : AE D) : cA D (cA D z) = z := by sorry

alias «Formalism».«IndefR».«Fin».«VacEx».«cA_cA'» := P2M_Formalism_IndefR_Fin_VacEx_cA_cA__51b3fb2f2097
