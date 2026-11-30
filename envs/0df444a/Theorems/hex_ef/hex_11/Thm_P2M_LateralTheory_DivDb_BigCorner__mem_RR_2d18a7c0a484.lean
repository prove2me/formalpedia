-- Prove2me | Theorems.hex_ef.hex_11.Thm_P2M_LateralTheory_DivDb_BigCorner__mem_RR_2d18a7c0a484
-- name    : P2M_LateralTheory_DivDb_BigCorner__mem_RR_2d18a7c0a484
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:50:54.198221+00:00
-- url     : https://prove2.me/theorems/ef119dd3-1d80-55b5-988a-b0d2f50ff39a
-- title:
--   P2 M Lateral Theory Div Db Big Corner  mem RR 2d18a7c0a484: P2 M Lateral Theory Div Db Big Corner  mem RR 2d18a7c0a484
-- statement:
--   The P2 M Lateral Theory Div Db Big Corner  mem RR 2d18a7c0a484 construction uses the P2 M Lateral Theory Div Db Big Corner  mem RR 2d18a7c0a484 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/BigCorner2.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/BigCorner2.lean#L45-L46

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_b0.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormalizedMatrixSpan
import Definitions.hex_42.hex_55.Def_Development_EtaleCohomology_DivisorCycles_BigCorner2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.BigCorner₂
open LateralTheory.DivDb
variable {Γ C : Type} [Group Γ] [Field C] {N n : ℕ}

theorem P2M_LateralTheory_DivDb_BigCorner__mem_RR_2d18a7c0a484 {ρ : Γ →* GL (Fin N) C} {A : Subalgebra C (Mat C N)} {hN : Normd ρ A} {x : Mat C N} :
    x ∈ RR ρ A hN ↔ x ∈ Submodule.span C (gens ρ A) := by sorry

alias «LateralTheory».«DivDb».«BigCorner₂».«mem_RR» := P2M_LateralTheory_DivDb_BigCorner__mem_RR_2d18a7c0a484
