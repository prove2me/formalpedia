-- Prove2me | Theorems.hex_ea.hex_2d.Thm_P2M_LateralTheory_DivDb_BigCorner__keeps_span_5ad895c59daa
-- name    : P2M_LateralTheory_DivDb_BigCorner__keeps_span_5ad895c59daa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:50:54.288322+00:00
-- url     : https://prove2.me/theorems/ea2d1624-dd85-51c6-b7c2-291b4b09e5a4
-- title:
--   P2 M Lateral Theory Div Db Big Corner  keeps span 5ad895c59daa: P2 M Lateral Theory Div Db Big Corner  keeps span 5ad895c59daa
-- statement:
--   The P2 M Lateral Theory Div Db Big Corner  keeps span 5ad895c59daa construction uses the P2 M Lateral Theory Div Db Big Corner  keeps span 5ad895c59daa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/BigCorner2.lean#L91-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/BigCorner2.lean#L91-L102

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

theorem P2M_LateralTheory_DivDb_BigCorner__keeps_span_5ad895c59daa (ρ : Γ →* GL (Fin N) C) (A : Subalgebra C (Mat C N)) (hK : Keeps ρ A)
    (W : Submodule C (Fin N → C)) (hW : ∀ g, ∀ v ∈ W, (ρ g : Mat C N) *ᵥ v ∈ W)
    {x : Mat C N} (hx : x ∈ Submodule.span C (gens ρ A)) : ∀ v ∈ W, x *ᵥ v ∈ W := by sorry

alias «LateralTheory».«DivDb».«BigCorner₂».«keeps_span» := P2M_LateralTheory_DivDb_BigCorner__keeps_span_5ad895c59daa
