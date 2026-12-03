-- Prove2me | Theorems.hex_ea.hex_e6.Thm_UpperTheory_V_AlgebraTools_Det_irrIffSpan
-- name    : UpperTheory.V.AlgebraTools.Det.irrIffSpan
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T21:02:02.522169+00:00
-- url     : https://prove2.me/theorems/eae6586b-04c7-5edf-ad69-5bf5cf6610a4
-- title:
--   Det: irr Iff Span
-- statement:
--   The Det construction uses the irr Iff Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/DeterminantRepresentations/IrrIffSpan.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/DeterminantRepresentations/IrrIffSpan.lean#L6-L9

import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
import Definitions.hex_72.hex_a9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrrIffSpan
import Definitions.hex_96.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_IrrIffSpan
import Theorems.hex_39.hex_ba.Thm_UpperTheory_Reformulated_B_Qe4_irrIffSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix

theorem UpperTheory.V.AlgebraTools.Det.irrIffSpan :
    ∀ {K G ι : Type} [Field K] [IsAlgClosed K] [Group G] [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι K),
    (∀ N : Submodule K (ι → K), (∀ g, ∀ v ∈ N, ρ g *ᵥ v ∈ N) → N = ⊥ ∨ N = ⊤) ↔ Submodule.span K (Set.range ρ) = ⊤ := by sorry
