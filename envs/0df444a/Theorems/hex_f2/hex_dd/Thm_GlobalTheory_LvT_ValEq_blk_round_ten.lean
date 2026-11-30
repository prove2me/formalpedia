-- Prove2me | Theorems.hex_f2.hex_dd.Thm_GlobalTheory_LvT_ValEq_blk_round_ten
-- name    : GlobalTheory.LvT.ValEq.blk_round_ten
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:55:32.640306+00:00
-- url     : https://prove2.me/theorems/f2dd326e-d92f-5e1d-bdc5-a7e2e59a6b6d
-- title:
--   Val Eq: blk round ten
-- statement:
--   The Val Eq construction uses the blk round ten property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValueLatticeAddSubgroupSmulMoveLaws.lean#L187-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValueLatticeAddSubgroupSmulMoveLaws.lean#L187-L190

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_f2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValueLatticeAddSubgroupSmulMoveLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.ValEq
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
open Formalism.UG.P

theorem GlobalTheory.LvT.ValEq.blk_round_ten {ι : Type} [Fintype ι] {n : ℕ} (l : ι → DomWeight n) (g : ι → GL (Fin n) ℂ)
    (f : ι → MvPolynomial (Fin n × Fin n) ℂ) :
    blk (fun τ => roundAct ℂ n (l τ) (g τ)) (ten f) = ten fun τ => roundAct ℂ n (l τ) (g τ) (f τ) := by sorry
