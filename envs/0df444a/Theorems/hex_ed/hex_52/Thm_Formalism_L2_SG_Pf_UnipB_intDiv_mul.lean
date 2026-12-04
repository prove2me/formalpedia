-- Prove2me | Theorems.hex_ed.hex_52.Thm_Formalism_L2_SG_Pf_UnipB_intDiv_mul
-- name    : Formalism.L2.SG.Pf.UnipB.intDiv_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:07:07.856006+00:00
-- url     : https://prove2.me/theorems/ed52a98f-58bb-5c02-9f47-779e5b83cfd8
-- title:
--   Unip B: int Div mul
-- statement:
--   The Unip B construction uses the int Div mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipRat.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipRat.lean#L46-L54

import Mathlib
import Definitions.hex_8d.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipReal
import Definitions.hex_09.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {E : Type*} [Field E] [NumberField E] [StarRing E]
variable {α β γ : Type*} [Fintype β]

theorem Formalism.L2.SG.Pf.UnipB.intDiv_mul {c d : ℕ} {M : Matrix α β E} {N : Matrix β γ E} (hM : IntDiv c M) (hN : IntDiv d N) :
    IntDiv (c * d) (M * N) := by sorry
