-- Prove2me | Theorems.hex_f4.hex_c1.Thm_GlobalTheory_VacLn_vac_ne_zero
-- name    : GlobalTheory.VacLn.vac_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:04:21.570384+00:00
-- url     : https://prove2.me/theorems/f4c14d2c-f48c-5bef-9c2c-5a8f73c0d188
-- title:
--   Vac Ln: vac ne zero
-- statement:
--   The Vac Ln construction uses the vac ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFockVacuumLineUniqueOfHeisenbergDerivati.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFockVacuumLineUniqueOfHeisenbergDerivati.lean#L17-L22

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPairApply
import Definitions.hex_80.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasArchDerivativeOnPureTensorUniqueAdelicOperatoStatement
import Definitions.hex_e6.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiTensorSumFockHeisenbergISmulSignConjVacuumStatement
import Definitions.hex_75.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTracePairingBilinearNondegenerateStatement
import Definitions.hex_e6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzComplexStructureVacuumSolutionEqSmulStatement
import Definitions.hex_b0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumEquationsInArchimedeanDarbouxCoordinatStatement
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFockVacuumLineUniqueOfHeisenbergDerivati
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory GlobalTheory.VacLn

theorem GlobalTheory.VacLn.vac_ne_zero {ι : Type} [Fintype ι] {P Q R S : ℕ} :
    (PiTensorProduct.tprod ℂ fun _ : ι => (1 : Pol P Q R S)) ≠ 0 := by sorry
