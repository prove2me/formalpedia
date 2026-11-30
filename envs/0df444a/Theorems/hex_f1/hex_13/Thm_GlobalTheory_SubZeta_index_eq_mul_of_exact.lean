-- Prove2me | Theorems.hex_f1.hex_13.Thm_GlobalTheory_SubZeta_index_eq_mul_of_exact
-- name    : GlobalTheory.SubZeta.index_eq_mul_of_exact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:02:34.274842+00:00
-- url     : https://prove2.me/theorems/f1132220-c897-5357-83a2-2bc7c510cce0
-- title:
--   Sub Zeta: index eq mul of exact
-- statement:
--   The Sub Zeta construction uses the index eq mul of exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumSublatticeIndexRpowLeSolomon.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumSublatticeIndexRpowLeSolomon.lean#L8-L15

import Mathlib
import Definitions.hex_8d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.SubZeta

theorem GlobalTheory.SubZeta.index_eq_mul_of_exact {G A B : Type*} [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
    (π : G →+ A) (hπ : Function.Surjective π) (ι : B →+ G) (hι : ι.range = π.ker)
    (H : AddSubgroup G) : H.index = (H.map π).index * (H.comap ι).index := by sorry
