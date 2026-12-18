-- Prove2me | Theorems.hex_ef.hex_d0.Thm_P2M_UpperTheory_TNZ_Grp_JacquetFiniteLength__hasFiniteLength_jacU_451f786ea151
-- name    : P2M_UpperTheory_TNZ_Grp_JacquetFiniteLength__hasFiniteLength_jacU_451f786ea151
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T10:41:23.56311+00:00
-- url     : https://prove2.me/theorems/efd013c0-4c9e-5827-9161-277b7fa08a86
-- title:
--   P2 M Upper Theory TNZ Grp Jacquet Finite Length  has Finite Length jac U 451f786ea151: P2 M Upper Theory TNZ Grp Jacquet Finite Length  has Finite Length jac U 451f786ea151
-- statement:
--   The P2 M Upper Theory TNZ Grp Jacquet Finite Length  has Finite Length jac U 451f786ea151 construction uses the P2 M Upper Theory TNZ Grp Jacquet Finite Length  has Finite Length jac U 451f786ea151 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/JacquetFiniteLength2.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/JacquetFiniteLength2.lean#L19-L23

import Definitions.hex_ec.hex_7b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CJDefs
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_c6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductionFiniteLength
import Definitions.hex_01.hex_2d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_JacquetFiniteLength2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.JacquetFiniteLength₂
variable {n : ℕ} (G : Grp k n)

theorem P2M_UpperTheory_TNZ_Grp_JacquetFiniteLength__hasFiniteLength_jacU_451f786ea151 (hBZ : GlobalTheory.Published.BernsteinZelevinskyFiniteness) {V : Type} [AddCommGroup V]
    [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V) (hπ : IsSmooth π) (hfl : HasFiniteLength π) :
    HasFiniteLength (jacU G.e π) := by sorry

alias «UpperTheory».«TNZ».«Grp».«JacquetFiniteLength₂».«hasFiniteLength_jacU» := P2M_UpperTheory_TNZ_Grp_JacquetFiniteLength__hasFiniteLength_jacU_451f786ea151
