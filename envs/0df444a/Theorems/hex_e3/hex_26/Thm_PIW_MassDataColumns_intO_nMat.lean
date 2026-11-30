-- Prove2me | Theorems.hex_e3.hex_26.Thm_PIW_MassDataColumns_intO_nMat
-- name    : PIW.MassDataColumns.intO_nMat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:45:59.745734+00:00
-- url     : https://prove2.me/theorems/e32644a5-015c-538a-bdc9-003857232771
-- title:
--   Mass Data Columns: int O n Mat
-- statement:
--   The Mass Data Columns construction uses the int O n Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/OneSubMulOneAdd.lean#L37-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/OneSubMulOneAdd.lean#L37-L54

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

theorem PIW.MassDataColumns.intO_nMat (o : Idx r k → Fin k → K) (l : Idx r k → K) (g : K) (hg : g ∈ O) (ho : ∀ s i, o s i ∈ O)
    (hl : ∀ s, ¬ IsW s → (l s)⁻¹ ∈ O) : IntO O (nMat o l g) := by sorry
