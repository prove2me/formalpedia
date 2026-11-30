-- Prove2me | Theorems.hex_dc.hex_6e.Thm_GlobalTheory_NormSum_MovedLattice_pt_add
-- name    : GlobalTheory.NormSum.MovedLattice.pt_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T09:43:42.112041+00:00
-- url     : https://prove2.me/theorems/dc6e524d-6634-4a1c-b412-c1dd1120c15e
-- title:
--   Moved Lattice: pt add
-- statement:
--   The Moved Lattice construction uses the pt add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmThetaLatticePointMemThetaLatticeOfAdelic.lean#L82-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmThetaLatticePointMemThetaLatticeOfAdelic.lean#L82-L86

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaLatticePointMemThetaLatticeOfAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.MovedLattice

theorem GlobalTheory.NormSum.MovedLattice.pt_add (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {N N' : ℕ}
    (y y' : Matrix (Fin N') (Fin N) D.host.E) :
    pt D (tor0 D cc δ) δ (y + y') = pt D (tor0 D cc δ) δ y + pt D (tor0 D cc δ) δ y' := by sorry
