-- Prove2me | Theorems.hex_e4.hex_25.Thm_GroundTheory_Arith_SchemeCoh_ChowGraph_isClosedImmersion_q_restrict
-- name    : GroundTheory.Arith.SchemeCoh.ChowGraph.isClosedImmersion_q_restrict
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:52:16.944264+00:00
-- url     : https://prove2.me/theorems/e425194a-f5b2-57d4-82c3-e361220b3bd3
-- title:
--   Chow Graph: is Closed Immersion q restrict
-- statement:
--   The Chow Graph construction uses the is Closed Immersion q restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowGraph.lean#L283-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowGraph.lean#L283-L304

import Mathlib
import Definitions.hex_a2.hex_76.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowProduct
import Definitions.hex_c3.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SchemeImage
import Definitions.hex_1a.hex_98.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowGraph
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
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.ChowGraph
variable {A : Type u} [CommRing A] {X : Scheme.{u}} (s : X ⟶ Spec (.of A))
  {k : ℕ} (n : Fin (k + 1) → ℕ) (U : Fin (k + 1) → X.Opens)
  (c : ∀ i, (U i).toScheme ⟶ (ProjSpace.stdOpen A (n i) 0).toScheme)
  (hc : ∀ i, c i ≫ (ProjSpace.stdOpen A (n i) 0).ι ≫ ProjSpace.toSpecBase A (n i) = (U i).ι ≫ s)
variable [IsProper (ProjSpace.mpStr A k n)]
variable [QuasiCompact (g s n U c hc)]
variable (i : Fin (k + 1))
variable [IsSeparated s]
omit [IsProper (ProjSpace.mpStr A k n)]

theorem GroundTheory.Arith.SchemeCoh.ChowGraph.isClosedImmersion_q_restrict [IsClosedImmersion (c i)] :
    IsClosedImmersion (q s n U c hc ∣_ V (A := A) n i) := by sorry
