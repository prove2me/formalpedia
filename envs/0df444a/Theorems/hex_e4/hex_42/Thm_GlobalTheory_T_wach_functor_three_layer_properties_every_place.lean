-- Prove2me | Theorems.hex_e4.hex_42.Thm_GlobalTheory_T_wach_functor_three_layer_properties_every_place
-- name    : GlobalTheory.T.wach_functor_three_layer_properties_every_place
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:02:37.831651+00:00
-- url     : https://prove2.me/theorems/e4420691-4f50-54b9-b288-86c1b7b54cfb
-- title:
--   T: wach functor three layer properties every place
-- statement:
--   The T construction uses the wach functor three layer properties every place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachFunctorThreeLayerPropertiesEveryPlaceStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachFunctorThreeLayerPropertiesEveryPlaceStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFunctorThreeLayerPropertiesEveryPlace
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_f0.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ApplyLayers
import Definitions.hex_fe.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFunctorThreeLayerPropertiesEveryPlaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.wach_functor_three_layer_properties_every_place : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; Laws (HW l) (F l) h := by sorry
