-- Prove2me | Theorems.hex_df.hex_aa.Thm_GlobalTheory_IntMatOpen_coe_intLat
-- name    : GlobalTheory.IntMatOpen.coe_intLat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:15:14.676192+00:00
-- url     : https://prove2.me/theorems/dfaa956d-7562-5bbb-8727-61846e95bf4f
-- title:
--   Int Mat Open: coe int Lat
-- statement:
--   The Int Mat Open construction uses the coe int Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenCompactIntegralMatrixAddSubgroup.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenCompactIntegralMatrixAddSubgroup.lean#L19-L28

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_55.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenCompactIntegralMatrixAddSubgroup
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.IntMatOpen
open IsDedekindDomain.HeightOneSpectrum

theorem GlobalTheory.IntMatOpen.coe_intLat (E : Type) [Field E] [NumberField E] (w : Pl E) (a b : ℕ) :
    (intLat E w a b : Set (Matrix (Fin a) (Fin b) (w.adicCompletion E))) =
      Set.pi Set.univ fun _ : Fin a => Set.pi Set.univ fun _ : Fin b =>
        (w.adicCompletionIntegers E : Set (w.adicCompletion E)) := by sorry
