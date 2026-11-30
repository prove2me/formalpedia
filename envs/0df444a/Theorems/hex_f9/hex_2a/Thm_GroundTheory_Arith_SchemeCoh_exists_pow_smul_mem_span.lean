-- Prove2me | Theorems.hex_f9.hex_2a.Thm_GroundTheory_Arith_SchemeCoh_exists_pow_smul_mem_span
-- name    : GroundTheory.Arith.SchemeCoh.exists_pow_smul_mem_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T07:58:27.279805+00:00
-- url     : https://prove2.me/theorems/f92a37b2-b8d5-5983-a1cd-4fdd68f11804
-- title:
--   Scheme Coh: exists pow smul mem span
-- statement:
--   The Scheme Coh construction uses the exists pow smul mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/QcohLocal.lean#L246-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/QcohLocal.lean#L246-L275

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
variable (F : X.Modules) [F.IsQuasicoherent]

theorem GroundTheory.Arith.SchemeCoh.exists_pow_smul_mem_span {U : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U)) {ι : Type*}
    [Fintype ι] (m : ι → Γ(F, U))
    (hm : Submodule.span Γ(X, X.basicOpen f) (Set.range fun i => resF F (X.basicOpen_le f) (m i)) = ⊤)
    (x : Γ(F, U)) : ∃ n : ℕ, f ^ n • x ∈ Submodule.span Γ(X, U) (Set.range m) := by sorry
