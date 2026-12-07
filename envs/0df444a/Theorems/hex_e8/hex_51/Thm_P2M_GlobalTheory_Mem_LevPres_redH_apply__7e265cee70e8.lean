-- Prove2me | Theorems.hex_e8.hex_51.Thm_P2M_GlobalTheory_Mem_LevPres_redH_apply__7e265cee70e8
-- name    : P2M_GlobalTheory_Mem_LevPres_redH_apply__7e265cee70e8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:26:46.368747+00:00
-- url     : https://prove2.me/theorems/e8517e8e-5953-567f-98d6-21f2f33fe1fc
-- title:
--   P2 M Global Theory Mem Lev Pres red H apply  7e265cee70e8: P2 M Global Theory Mem Lev Pres red H apply  7e265cee70e8
-- statement:
--   The P2 M Global Theory Mem Lev Pres red H apply  7e265cee70e8 construction uses the P2 M Global Theory Mem Lev Pres red H apply  7e265cee70e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftAdelicFormLevelTypeEqColumnLevel.lean#L90-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftAdelicFormLevelTypeEqColumnLevel.lean#L90-L94

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_5c.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeColPts
import Definitions.hex_a3.hex_25.Def_Formalism_LocalToGlobal_Columns_InputsGenus
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_b4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockTriangularBlockIndexOfIffColBlockUTTwoBlockStatement
import Definitions.hex_0f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopBlockEqOneIffMemColHKStatement
import Definitions.hex_b6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondBlockDetEqBlockDetOfSumPartitionsStatement
import Definitions.hex_88.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftLevelCharacterTypePrimeEqColumnCharacterStatement
import Definitions.hex_7e.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftResidueTwistCharacterEqResCharStatement
import Definitions.hex_e0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypePrimesDisjointTwistChosenPrimesStatement
import Definitions.hex_8c.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftAdelicFormLevelTypeEqColumnLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevPres
open Formalism.L2.DIV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (SG : Finset (Pl E)) (H : Subgroup (Formalism.L2.Col.GLG E n SG))

theorem P2M_GlobalTheory_Mem_LevPres_redH_apply__7e265cee70e8 (m : Formalism.L2.Col.JH hc n ∅ SG H) (w : SG) :
    ((Formalism.L2.Col.redH hc n ∅ SG H m : H) : Formalism.L2.Col.GLG E n SG) w =
      redFn (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) w.1 ((m : Formalism.L2.Col.J0 hc n ∅) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := by sorry

alias «GlobalTheory».«Mem».«LevPres».«redH_apply'» := P2M_GlobalTheory_Mem_LevPres_redH_apply__7e265cee70e8
