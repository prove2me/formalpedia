-- Prove2me | Theorems.hex_e8.hex_94.Thm_GlobalTheory_CrysSubRep_le_entExt
-- name    : GlobalTheory.CrysSubRep.le_entExt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:30:08.152257+00:00
-- url     : https://prove2.me/theorems/e89435b3-e7b3-5dda-aa26-28a9dcfaebd6
-- title:
--   Crys Sub Rep: le ent Ext
-- statement:
--   The Crys Sub Rep construction uses the le ent Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsModelOfMem.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsModelOfMem.lean#L23-L24

import Mathlib
import Definitions.hex_df.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmDOne
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9b.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineAndJumps
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.Per GlobalTheory.AdmBr
open GlobalTheory GlobalTheory.CrysSubRep
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CrysSubRep.le_entExt (L : FinExt l) {d a : ℕ} (M : Matrix (Fin d) (Fin a) (Om l)) :
    L.1 ≤ (entExt L M).1 := by sorry
