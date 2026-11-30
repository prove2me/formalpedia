-- Prove2me | Theorems.hex_e4.hex_c1.Thm_UpperTheory_Reformulated_B_Ud9_exists_indep_of_sat
-- name    : UpperTheory.Reformulated.B.Ud9.exists_indep_of_sat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:56.157467+00:00
-- url     : https://prove2.me/theorems/e4c1fc9f-3b0a-501c-b3fe-a3fbe8743127
-- title:
--   Ud9: exists indep of sat
-- statement:
--   The Ud9 construction uses the exists indep of sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsIndepOfSat.lean#L3-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsIndepOfSat.lean#L3-L58

import Mathlib
import Definitions.hex_b4.hex_59.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsIndepOfSat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Ud9.exists_indep_of_sat :
    ∀ {R E : Type} [inst : CommRing R] [IsDomain R] [IsNoetherianRing R]
    [inst_3 : AddCommGroup E] [inst_4 : _root_.Module R E] [Module.Finite R E] [Module.IsTorsionFree R E] (T : Set E)
    (F : Submodule R E),
    (∀ (x : E), x ∈ F ↔ ∃ (a : R), a ≠ (0 : R) ∧ a • x ∈ Submodule.span R T) →
      ∃ (f : Fin (Module.finrank R ↥F) → E), (∀ (j : Fin (Module.finrank R ↥F)), f j ∈ T) ∧ LinearIndependent R f := by sorry
