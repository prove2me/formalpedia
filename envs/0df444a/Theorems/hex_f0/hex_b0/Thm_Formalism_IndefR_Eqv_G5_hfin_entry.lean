-- Prove2me | Theorems.hex_f0.hex_b0.Thm_Formalism_IndefR_Eqv_G5_hfin_entry
-- name    : Formalism.IndefR.Eqv.G5.hfin_entry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:07:21.84605+00:00
-- url     : https://prove2.me/theorems/f0b00943-ca6e-577f-a7de-5d854f00c604
-- title:
--   G5: hfin entry
-- statement:
--   The G5 construction uses the hfin entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/HfinExistsMat.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/HfinExistsMat.lean#L20-L24

import Definitions.hex_1f.hex_e8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_TnsIsTopologicalAddGroup
import Definitions.hex_db.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_HfinExistsMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.G5
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.IndefR.Eqv.G5.hfin_entry {M : ℕ} (g : GL (Fin M) E) (i j : Fin M) :
    ((Formalism.UG.bc (inclR (F := F) (AF F)) g : GL (Fin M) (AF F ⊗[F] E)) :
      Matrix (Fin M) (Fin M) (AF F ⊗[F] E)) i j =
      inclR (AF F) ((g : Matrix (Fin M) (Fin M) E) i j) := by sorry
