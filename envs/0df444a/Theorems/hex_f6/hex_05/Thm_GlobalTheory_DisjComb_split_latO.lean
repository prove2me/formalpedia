-- Prove2me | Theorems.hex_f6.hex_05.Thm_GlobalTheory_DisjComb_split_latO
-- name    : GlobalTheory.DisjComb.split_latO
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T02:19:01.14401+00:00
-- url     : https://prove2.me/theorems/f60511ee-f372-578a-8b46-03f452732101
-- title:
--   Disj Comb: split lat O
-- statement:
--   The Disj Comb construction uses the split lat O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergCombinationDisjointPlacesCommuteVacua.lean#L128-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergCombinationDisjointPlacesCommuteVacua.lean#L128-L153

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_37.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSelfAnnihilatorAtPlaces
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_f3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationDisjointPlacesCommuteVacua
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DisjComb
open GlobalTheory.FinPl.LatMem
variable {D : D7}
set_option maxHeartbeats 1000000

theorem GlobalTheory.DisjComb.split_latO (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1)) {S T : HSp D} {LS : Lat S} {LT : Lat T}
    (hLS : IsSelfDualC S LS) (hLT : IsSelfDualC T LT) {P P' : Pl D → Prop} (hd : ∀ p, P p → ¬ P' p) {u : WO S T}
    (hu : u ∈ latO S T (LS : Set _) (LT : Set _) (fun p => P p ∨ P' p)) :
    MxAt P (idem P • u) ∧ MxAt P' (u - idem P • u) ∧ idem P • u ∈ latO S T (LS : Set _) (LT : Set _) P ∧
      u - idem P • u ∈ latO S T (LS : Set _) (LT : Set _) P' := by sorry
