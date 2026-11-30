-- Prove2me | Theorems.hex_e3.hex_9f.Thm_GlobalTheory_RowLev_ES_eq_zSet
-- name    : GlobalTheory.RowLev.ES_eq_zSet
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:42:20.639784+00:00
-- url     : https://prove2.me/theorems/e39ff7d8-e47e-5f6a-86cd-1e9bc8a90500
-- title:
--   Row Lev: ES eq z Set
-- statement:
--   The Row Lev construction uses the ES eq z Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/TupOfOneMemLabT.lean#L143-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/TupOfOneMemLabT.lean#L143-L152

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_30.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TupOfOneMemLabT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowLev
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Polynomial
variable (D : D7)
attribute [local instance] GlobalTheory.RowLev.factTypePrime
attribute [local instance] GlobalTheory.RowLev.neZeroTypePrime
variable {D}

theorem GlobalTheory.RowLev.ES_eq_zSet (S : Set (Tup2 D)) :
    ES D S = zSet (ι := Σ k : Fin 2, D.nd.PlG k) (G := fun kv => GL (Fin D.R.r) (ZMod (D.host.g kv.1)))
      (Lab := fun kv => (ZMod (D.host.g kv.1))[X]) (fun kv => D.ntypes.eSer kv.1)
      {t | (fun k v => t ⟨k, v⟩) ∈ S} := by sorry
