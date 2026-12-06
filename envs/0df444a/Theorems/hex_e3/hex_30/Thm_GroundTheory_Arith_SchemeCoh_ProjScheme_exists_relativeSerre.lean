-- Prove2me | Theorems.hex_e3.hex_30.Thm_GroundTheory_Arith_SchemeCoh_ProjScheme_exists_relativeSerre
-- name    : GroundTheory.Arith.SchemeCoh.ProjScheme.exists_relativeSerre
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:20:21.581006+00:00
-- url     : https://prove2.me/theorems/e330ca7b-4c9b-5240-95ac-949ab8ff1d70
-- title:
--   Proj Scheme: exists relative Serre
-- statement:
--   The Proj Scheme construction uses the exists relative Serre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/RelativeSerre.lean#L20-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/RelativeSerre.lean#L20-L107

import Mathlib
import Definitions.hex_9d.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelSerreSections
import Definitions.hex_99.hex_69.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_AcyclicLeray
import Definitions.hex_f1.hex_ea.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_QcqsPushforward
import Definitions.hex_a2.hex_76.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowProduct
import Definitions.hex_a0.hex_de.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelativeSerre
import Theorems.hex_67.hex_d6.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_pushforward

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
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
universe u
noncomputable section
attribute [local instance] algebraOfOver
open GroundTheory.Arith.SchemeCoh.ProjScheme

theorem GroundTheory.Arith.SchemeCoh.ProjScheme.exists_relativeSerre {A : Type u} [CommRing A] [IsNoetherianRing A] {X X' : Scheme.{u}}
    [X.Over (Spec (.of A))] [X'.Over (Spec (.of A))] [IsSeparated (X ↘ Spec (.of A))]
    [CompactSpace X] [IsLocallyNoetherian X] {N : ℕ} (i : X' ⟶ projectiveSpace A N)
    [IsClosedImmersion i] [i.IsOver (Spec (.of A))] (ψ : X' ⟶ X) [ψ.IsOver (Spec (.of A))]
    (G : X'.Modules) (hG : IsCoherent G) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      IsCoherent ((Scheme.Modules.pushforward ψ).obj (ProjScheme.twist i G n)) ∧
      ∀ p : ℕ, Nonempty (Sheaf.H.{u} (modulesAb (ProjScheme.twist i G n)) p ≃ₗ[A]
        Sheaf.H.{u} (modulesAb ((Scheme.Modules.pushforward ψ).obj (ProjScheme.twist i G n))) p) := by sorry
