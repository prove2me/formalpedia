-- Prove2me | Theorems.hex_e3.hex_a9.Thm_PIW_MassDataColumns_row_unit_iff
-- name    : PIW.MassDataColumns.row_unit_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:06:56.567033+00:00
-- url     : https://prove2.me/theorems/e3a96c6c-f447-5ecb-89b3-d3269100d45f
-- title:
--   Mass Data Columns: row unit iff
-- statement:
--   The Mass Data Columns construction uses the row unit iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/HFrame.lean#L119-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/HFrame.lean#L119-L126

import Definitions.hex_f7.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HBlock
import Definitions.hex_d0.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HFrame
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
variable {A : Type} [CommRing A] {r k : ℕ}
variable {K : Type} [Field K] {r k : ℕ}

theorem PIW.MassDataColumns.row_unit_iff (M : Matrix (Idx r k) (Idx r k) K) (s : Idx r k) :
    Mᵀ *ᵥ Pi.single s 1 = Pi.single s 1 ↔ ∀ t, M s t = (1 : Matrix (Idx r k) (Idx r k) K) s t := by sorry
