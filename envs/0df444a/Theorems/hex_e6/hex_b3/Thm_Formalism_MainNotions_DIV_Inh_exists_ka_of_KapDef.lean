-- Prove2me | Theorems.hex_e6.hex_b3.Thm_Formalism_MainNotions_DIV_Inh_exists_ka_of_KapDef
-- name    : Formalism.MainNotions.DIV.Inh.exists_ka_of_KapDef
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:49:21.462546+00:00
-- url     : https://prove2.me/theorems/e6b36d57-dd3f-531d-88fc-693223767cc7
-- title:
--   Inh: exists ka of Kap Def
-- statement:
--   The Inh construction uses the exists ka of Kap Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/LiftErrorLocal.lean#L263-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/LiftErrorLocal.lean#L263-L369

import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_6a.hex_9c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_LiftErrorLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions

theorem Formalism.MainNotions.DIV.Inh.exists_ka_of_KapDef (D : D7) (hK : DV.KapDef D) (n : ℕ) (hn : Even n) :
    ∃ ka : ∀ j, WeightFamilies.Wt D j,
      (∀ j, 1 ≤ j → j ≤ D.R.m → ∀ τ i, ((ka j).aP τ i : ℤ) = D.what₂.kaBig j τ i) ∧
      (∀ j, 1 ≤ j → j ≤ D.R.m → ∀ τ c, ((ka j).aM τ c : ℤ) = -D.what₂.kaSmall j τ (Fin.rev c)) ∧
      ∀ j, (ka j).n = n := by sorry
