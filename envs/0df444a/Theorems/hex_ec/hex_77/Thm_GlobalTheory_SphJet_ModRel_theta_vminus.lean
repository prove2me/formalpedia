-- Prove2me | Theorems.hex_ec.hex_77.Thm_GlobalTheory_SphJet_ModRel_theta_vminus
-- name    : GlobalTheory.SphJet.ModRel.theta_vminus
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:05:52.95304+00:00
-- url     : https://prove2.me/theorems/ec7743f5-43e6-5caa-b298-518cb97c0d72
-- title:
--   Mod Rel: theta vminus
-- statement:
--   The Mod Rel construction uses the theta vminus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompressedWordsGlWordJetRelationsOfNoTypes.lean#L24-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompressedWordsGlWordJetRelationsOfNoTypes.lean#L24-L41

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_c2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompressedWordsGlWordJetRelationsOfNoTypes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.SphJet GlobalTheory.SphJet.ModRel

theorem GlobalTheory.SphJet.ModRel.theta_vminus {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ} {ε : Fin n → Bool}
    {E : Fin n → Fin n → Module.End ℂ V} {Λ : Fin n → ℝ} {u : V} (hg : GlRel E)
    (h0 : ∀ a b : Fin n, a < b → ε a ≠ ε b → ∀ x : V, KHighest ε E (Λ - root a b) x → x = 0) :
    Vminus ε E Λ u ≤ LinearMap.ker (thetaA E 1) := by sorry
