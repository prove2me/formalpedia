-- Prove2me | Theorems.hex_e6.hex_4b.Thm_GlobalTheory_T_finiteLength_lattice_projection_quotient
-- name    : GlobalTheory.T.finiteLength_lattice_projection_quotient
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:22:49.359424+00:00
-- url     : https://prove2.me/theorems/e64b5eb4-1954-5535-becc-a82a771c9e6c
-- title:
--   T: finite Length lattice projection quotient
-- statement:
--   The T construction uses the finite Length lattice projection quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteLengthLatticeProjectionQuotientStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteLengthLatticeProjectionQuotientStatement.lean#L5-L6

import Mathlib
import Definitions.hex_e7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthLatticeProjectionQuotient
import Mathlib
import Definitions.hex_a9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthLatticeProjectionQuotientStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finiteLength_lattice_projection_quotient : ∀ (O K V : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] (L : Submodule O V) (G B : Submodule K V), L.FG → Disjoint G B → Module.length O (↥(G.restrictScalars O ⊓ (L ⊔ B.restrictScalars O)) ⧸ (L ⊓ G.restrictScalars O).comap (G.restrictScalars O ⊓ (L ⊔ B.restrictScalars O)).subtype) ≠ ⊤ ∨ ¬ (Submodule.span K (L : Set V) = ⊤ ∧ G ⊔ B = ⊤) := by sorry
