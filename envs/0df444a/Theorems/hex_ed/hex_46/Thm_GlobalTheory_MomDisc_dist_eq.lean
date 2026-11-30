-- Prove2me | Theorems.hex_ed.hex_46.Thm_GlobalTheory_MomDisc_dist_eq
-- name    : GlobalTheory.MomDisc.dist_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:18:18.183808+00:00
-- url     : https://prove2.me/theorems/ed46ee6e-a908-4e81-8f64-de4f44fd9d30
-- title:
--   Mom Disc: dist eq
-- statement:
--   The Mom Disc construction uses the dist eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormDiscriminantSuperlatticeOddIndexEq.lean#L116-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormDiscriminantSuperlatticeOddIndexEq.lean#L116-L135

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProdStatement
import Definitions.hex_c1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormDiscriminantSuperlatticeOddIndexEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.MomDisc
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomDisc.dist_eq (M : Mdl q) (hOk : M.Ok) {n : ℕ} (hc : Nat.Coprime n q) {p p' : ℂ}
    (hp : (n : ℂ) * p ∈ M.L.lattice) (hp' : (n : ℂ) * p' ∈ M.L.lattice) (h1 : p ∉ M.L.lattice)
    (h2 : p' ∉ M.L.lattice) (h3 : p + p' ∉ M.L.lattice) (h4 : p - p' ∉ M.L.lattice) :
    ‖M.ι (M.L.weierstrassP p - M.L.weierstrassP p')‖ = ‖M.ι (M.c ^ 2)‖ := by sorry
