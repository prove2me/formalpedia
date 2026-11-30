-- Prove2me | Theorems.hex_e2.hex_b9.Thm_PIW_MassDataColumns_nMat_col_frame
-- name    : PIW.MassDataColumns.nMat_col_frame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:46:16.338161+00:00
-- url     : https://prove2.me/theorems/e2b9ad4f-46b1-5920-a0bb-30d32ddfc2bb
-- title:
--   Mass Data Columns: n Mat col frame
-- statement:
--   The Mass Data Columns construction uses the n Mat col frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/OneSubMulOneAdd.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/OneSubMulOneAdd.lean#L21-L29

import Definitions.hex_0e.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdaptGen
import Definitions.hex_aa.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_OneSubMulOneAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Matrix Formalism.FourierDecayAlt.S3
open scoped Matrix
variable {K : Type} [Field K] (O : Subring K) {r k : ℕ}

theorem PIW.MassDataColumns.nMat_col_frame (o : Idx r k → Fin k → K) (l : Idx r k → K) (g : K) (s : Idx r k) (hs : ¬ IsW s) :
    nMat o l g *ᵥ Pi.single s 1 = 0 := by sorry
