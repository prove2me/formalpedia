-- Prove2me | Theorems.hex_ff.hex_60.Thm_MassDataMassesW_SplitW_QQ_symm_eq_add
-- name    : MassDataMassesW.SplitW.QQ_symm_eq_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:54:21.71539+00:00
-- url     : https://prove2.me/theorems/ff609d9f-39d8-5edc-beea-e42add122460
-- title:
--   Split W: QQ symm eq add
-- statement:
--   The Split W construction uses the QQ symm eq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/ProdFirstProjectionSmul.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/ProdFirstProjectionSmul.lean#L80-L82

import Mathlib
import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_dc.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ProdFirstProjectionSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW MassDataMassesW.SplitW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (R1 R2 : Type) [CommRing R1] [Algebra F R1] [CommRing R2] [Algebra F R2]

theorem MassDataMassesW.SplitW.QQ_symm_eq_add (p : (R1 ⊗[F] E) × (R2 ⊗[F] E)) :
    (QQ R1 R2).symm p = j1 R1 R2 p.1 + j2 R1 R2 p.2 := by sorry
