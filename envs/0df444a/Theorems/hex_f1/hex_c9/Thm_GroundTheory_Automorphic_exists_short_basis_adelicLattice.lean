-- Prove2me | Theorems.hex_f1.hex_c9.Thm_GroundTheory_Automorphic_exists_short_basis_adelicLattice
-- name    : GroundTheory.Automorphic.exists_short_basis_adelicLattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:16:15.989425+00:00
-- url     : https://prove2.me/theorems/f1c94581-a90c-519d-9f1e-fd855ad32187
-- title:
--   Automorphic: exists short basis adelic Lattice
-- statement:
--   The Automorphic construction uses the exists short basis adelic Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L123-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L123-L285

import Mathlib
import Definitions.hex_83.hex_75.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Reconstruction
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι E}
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)

theorem GroundTheory.Automorphic.exists_short_basis_adelicLattice (hreal : ∀ w : InfinitePlace K, w.IsReal)
    (hHerm : IsHermitianFor (conjHom K E) H) {θ : K}
    (hθ : ∀ (w : InfinitePlace K) (hw : w.IsReal) (v : ι × κ → ℝ), v ≠ 0 →
      0 < ∑ a, ∑ c, v a * v c * embedding_of_isReal hw (θ * traceGram H b a c))
    {c₀ : ℤ} (hc₀ : c₀ ≠ 0)
    (hQint : ∀ (g : unitaryPoints K E H (FinAdele K)) (x y : ι → K ⊗[K] E),
      x ∈ adelicLattice b H g → y ∈ adelicLattice b H g → ∃ n : ℤ, (c₀ : ℚ) * ratForm H θ x y = n)
    {m : ℤ} (hm0 : m ≠ 0)
    (hdual : ∀ (g : unitaryPoints K E H (FinAdele K)) (v : ι → K ⊗[K] E),
      (∀ x ∈ adelicLattice b H g, ∃ n : ℤ, ratForm H θ v x = n) → (m : K) • v ∈ adelicLattice b H g)
    (g : unitaryPoints K E H (FinAdele K)) :
    ∃ x : Fin (Fintype.card ((ι × κ) × IntBasisIdx K)) → ι → K ⊗[K] E,
      (∀ i, x i ∈ adelicLattice b H g) ∧ LinearIndependent ℝ (fun i => ratEmb b (x i)) ∧
      ∀ i, (ratForm H θ (x i) (x i) : ℝ) ≤ shortBasisBound (Fintype.card ((ι × κ) × IntBasisIdx K))
        (Real.sqrt (1 / (|(c₀ : ℝ)| * (m : ℝ) ^ 2))) ^ 2 := by sorry
