-- Prove2me | Theorems.hex_ff.hex_47.Thm_GlobalTheory_SphJet_riesz_arr_mem_Nset
-- name    : GlobalTheory.SphJet.riesz_arr_mem_Nset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:06:07.724495+00:00
-- url     : https://prove2.me/theorems/ff479f94-ded4-5439-be0b-5b0d04d3d34d
-- title:
--   Sph Jet: riesz arr mem Nset
-- statement:
--   The Sph Jet construction uses the riesz arr mem Nset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GlWordJetRelationsEqZeroOfNil.lean#L45-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GlWordJetRelationsEqZeroOfNil.lean#L45-L112

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_34.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetRelPermAndCompactVanish
import Definitions.hex_48.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlWordJetRelationsMultiplicationEquivariantStatement
import Definitions.hex_66.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlWordJetRelationsEqZeroOfNil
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
open GlobalTheory GlobalTheory.SphJet
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] {n : ℕ} {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ V} {Λ : Fin n → ℝ}
  {u : V} {j : W →ₗᵢ[ℂ] V}

theorem GlobalTheory.SphJet.riesz_arr_mem_Nset {B : List (Fin n × Fin n) → W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} {m : ℕ} (hL : LowData ε E Λ u j)
    (hB : JetRel ε E Λ u j B) (h0 : ∀ l : List (Fin n × Fin n), l.length ≤ m → B l = 0) (y : W)
    (g : (Fin (m + 1) → Fin n × Fin n) → W)
    (hg : ∀ α x, ⟪g α, x⟫_ℂ = B (List.ofFn α).reverse y x) :
    arrTo V n (m + 1) (fun α => j (g α)) ∈ Nset ε E Λ u m := by sorry
