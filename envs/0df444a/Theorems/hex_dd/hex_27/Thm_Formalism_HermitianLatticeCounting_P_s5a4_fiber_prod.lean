-- Prove2me | Theorems.hex_dd.hex_27.Thm_Formalism_HermitianLatticeCounting_P_s5a4_fiber_prod
-- name    : Formalism.HermitianLatticeCounting.P.s5a4_fiber_prod
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:42:26.326844+00:00
-- url     : https://prove2.me/theorems/dd27b4ab-fe93-4835-8b0f-95e62a7221c5
-- title:
--   P: s5a4 fiber prod
-- statement:
--   The P construction uses the s5a4 fiber prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FlagUnipotentLattices/MinkowskiFactorialBounds/IntegerGroupLocalParametrization.lean#L1149-L1161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FlagUnipotentLattices/MinkowskiFactorialBounds/IntegerGroupLocalParametrization.lean#L1149-L1161

import Mathlib
import Definitions.hex_05.hex_8c.Def_Formalism_FlagUnipotentLattices_LatticeDeterminantIndexSq
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_40.hex_eb.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_IntegerGroupLocalParametrization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField nonZeroDivisors Finset
noncomputable section
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.P
open Formalism.HermitianLatticeCounting.LocalIntegralStructure Formalism.HermitianLatticeCounting.P.IntegralityLocalGlobal
set_option linter.all false

theorem Formalism.HermitianLatticeCounting.P.s5a4_fiber_prod {α : Type} {n : ℕ} (g : α → Fin n) (f : α → ℕ) (s : Multiset α) :
    ∏ i, ((s.filter (fun a => g a = i)).map f).prod = (s.map f).prod := by sorry
