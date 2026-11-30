-- Prove2me | Theorems.hex_f3.hex_a1.Thm_GlobalTheory_LKCount_MassChange_qmass_eq_of_fibre
-- name    : GlobalTheory.LKCount.MassChange.qmass_eq_of_fibre
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:45:06.394808+00:00
-- url     : https://prove2.me/theorems/f3a1afee-a363-509c-94a1-fd36ec2b6c9b
-- title:
--   Mass Change: qmass eq of fibre
-- statement:
--   The Mass Change construction uses the qmass eq of fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MassMulVolumeCommensurable.lean#L43-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MassMulVolumeCommensurable.lean#L43-L112

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_1d.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerMassQuotient
import Definitions.hex_a6.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreFiniteCard
import Definitions.hex_d2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MassMulVolumeCommensurable
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.LKCount GlobalTheory.LKCount.MassChange
open Formalism.L2.SG.Pf.StabilizerMassQuotient
variable {Γ : Type*} [Group Γ]

theorem GlobalTheory.LKCount.MassChange.qmass_eq_of_fibre {A B : Type*} [MulAction Γ A] [MulAction Γ B] (f : A → B)
    (hf : ∀ (g : Γ) (a : A), f (g • a) = g • f a) (N : ℕ) (hN0 : N ≠ 0)
    (hfin : ∀ b, Finite {a : A // f a = b}) (hN : ∀ b, Nat.card {a : A // f a = b} = N)
    (hS : ∀ b : B, Finite (MulAction.stabilizer Γ b)) :
    qmass Γ A = N * qmass Γ B := by sorry
