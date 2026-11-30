-- Prove2me | Theorems.hex_f3.hex_fe.Thm_GlobalTheory_UnitaryTransvection_gen
-- name    : GlobalTheory.UnitaryTransvection.gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:14:11.935069+00:00
-- url     : https://prove2.me/theorems/f3fe909e-96f0-5c9c-a701-8ce6f93ba44e
-- title:
--   Unitary Transvection: gen
-- statement:
--   The Unitary Transvection construction uses the gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryTransvectionMovesLatticeAtPrime.lean#L52-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryTransvectionMovesLatticeAtPrime.lean#L52-L61

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_f5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryTransvectionMovesLatticeAtPrime
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.UnitaryTransvection

theorem GlobalTheory.UnitaryTransvection.gen {D : D7} {n : ℕ} (s : Matrix (Fin n) (Fin n) D.host.E) (c : D.host.E) (M N : Lat D n)
    (z : Fin n → D.host.E) (hM : ∀ y ∈ M, c • s.mulVec y ∈ N) (hz : c • s.mulVec z ∈ N) :
    ∀ v ∈ M ⊔ Submodule.span (𝓞 D.host.E) {z}, c • s.mulVec v ∈ N := by sorry
