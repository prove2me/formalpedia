-- Prove2me | Theorems.hex_e1.hex_af.Thm_Formalism_L2_Col_split_NmOp
-- name    : Formalism.L2.Col.split_NmOp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:15:33.656727+00:00
-- url     : https://prove2.me/theorems/e1afbf15-1a4b-58d6-9a3c-50401d6cd170
-- title:
--   Col: split Nm Op
-- statement:
--   The Col construction uses the split Nm Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTRank.lean#L276-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTRank.lean#L276-L300

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
open Classical

theorem Formalism.L2.Col.split_NmOp (u : Pr.Word) (j : ℕ) (σ : (colGSD W Ch u j).Slice (DiaG X.E (Pr.vT u)))
    (P : {P // P ∈ Pr.vT u}) (φ : ColV W Ch u j) :
    letI : ∀ P : {P // P ∈ Pr.vT u}, Fintype (𝓞 X.E ⧸ P.1.asIdeal)ˣ := fun P => fintypeResU P.1
    σ.split (NmOp W Ch u j P φ) = RamFun.nmF X.K _ P (σ.split φ) := by sorry
