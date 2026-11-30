-- Prove2me | Theorems.hex_f0.hex_43.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_qh_one_mem
-- name    : Formalism.InvariantFactorPaths.ColumnFamilies.qh_one_mem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:19:25.570375+00:00
-- url     : https://prove2.me/theorems/f043a644-d8dc-4553-a007-1d029ed129a8
-- title:
--   Column Families: qh one mem
-- statement:
--   The Column Families construction uses the qh one mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/DualWeylProofs/QhDetZpowMem.lean#L105-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/DualWeylProofs/QhDetZpowMem.lean#L105-L106

import Definitions.hex_c2.hex_48.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_StatementH
import Definitions.hex_f1.hex_68.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_QhDetZpowMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.ColumnFamilies
variable {n : ℕ} {R : Type} [CommRing R]

theorem Formalism.InvariantFactorPaths.ColumnFamilies.qh_one_mem : (1 : GLCoord R n) ∈ inducedSections R (0 : Fin n → ℤ) := by sorry
