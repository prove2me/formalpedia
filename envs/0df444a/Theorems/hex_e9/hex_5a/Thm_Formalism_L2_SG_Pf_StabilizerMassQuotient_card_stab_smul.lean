-- Prove2me | Theorems.hex_e9.hex_5a.Thm_Formalism_L2_SG_Pf_StabilizerMassQuotient_card_stab_smul
-- name    : Formalism.L2.SG.Pf.StabilizerMassQuotient.card_stab_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:16:21.503787+00:00
-- url     : https://prove2.me/theorems/e95a5514-7d0a-401b-8114-6916cf7180c3
-- title:
--   Stabilizer Mass Quotient: card stab smul
-- statement:
--   The Stabilizer Mass Quotient construction uses the card stab smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabilizerMassQuotient.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabilizerMassQuotient.lean#L16-L26

import Mathlib
import Definitions.hex_1d.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerMassQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerMassQuotient
variable (Γ : Type*) [Group Γ]
variable {Γ}

theorem Formalism.L2.SG.Pf.StabilizerMassQuotient.card_stab_smul {A : Type*} [MulAction Γ A] (g : Γ) (a : A) :
    Nat.card (MulAction.stabilizer Γ (g • a)) = Nat.card (MulAction.stabilizer Γ a) := by sorry
