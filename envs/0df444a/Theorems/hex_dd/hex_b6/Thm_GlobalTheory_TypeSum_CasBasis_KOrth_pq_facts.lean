-- Prove2me | Theorems.hex_dd.hex_b6.Thm_GlobalTheory_TypeSum_CasBasis_KOrth_pq_facts
-- name    : GlobalTheory.TypeSum.CasBasis.KOrth.pq_facts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:57:44.21883+00:00
-- url     : https://prove2.me/theorems/ddb61c66-9447-5cbb-b438-57876e4b0120
-- title:
--   KOrth: pq facts
-- statement:
--   The KOrth construction uses the pq facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SkewHermitianOrthonormalBasisTraceOrthonormal.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SkewHermitianOrthonormalBasisTraceOrthonormal.lean#L72-L78

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_5a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SkewHermitianOrthonormalBasisTraceOrthonormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.TypeSum.CasBasis.KOrth
variable {n : ℕ}

theorem GlobalTheory.TypeSum.CasBasis.KOrth.pq_facts {p q : Fin n × Fin n} (hp : p.1 < p.2) (hq : q.1 < q.2) (hpq : p ≠ q) :
    ¬ (p.2 = q.1 ∧ p.1 = q.2) ∧ ¬ (p.2 = q.2 ∧ p.1 = q.1) ∧ ¬ (p.1 = q.1 ∧ p.2 = q.2) ∧
      ¬ (p.1 = q.2 ∧ p.2 = q.1) := by sorry
