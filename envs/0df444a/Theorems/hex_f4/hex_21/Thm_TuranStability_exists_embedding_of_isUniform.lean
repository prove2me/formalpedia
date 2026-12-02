-- Prove2me | Theorems.hex_f4.hex_21.Thm_TuranStability_exists_embedding_of_isUniform
-- name    : TuranStability.exists_embedding_of_isUniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:08:40.226878+00:00
-- url     : https://prove2.me/theorems/f4214ad4-4dbe-52bc-915a-531b469bcdc1
-- title:
--   Turan Stability: exists embedding of is Uniform
-- statement:
--   **Embedding lemma, uniform form.** Under the hypotheses of `exists_embedding`, with the
--   robust density condition replaced by: every pair of distinct parts is `ε`-uniform with edge
--   density at least `d + ε`, and `2 k ε ≤ d ^ k`.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/Solution.lean#L159-L167
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/Solution.lean#L159-L167

module
public import Mathlib
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
public import Definitions.hex_81.hex_9e.Def_TuranStability_Solution
public import Theorems.hex_80.hex_f4.Thm_TuranStability_Embedding_exists_embedding_of_isUniform

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open TuranStability
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]

theorem TuranStability.exists_embedding_of_isUniform {β : Type*} [Fintype β]
    (L : SimpleGraph β) {r : ℕ} (c : β → Fin r) (hc : ∀ x y, L.Adj x y → c x ≠ c y)
    (s : Fin r → Finset α) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hεd : 2 * card β * ε ≤ d ^ card β) (hsize : ∀ i, 2 * card β ≤ d ^ card β * #(s i))
    (hu : ∀ i j, i ≠ j → G.IsUniform ε (s i) (s j))
    (hdens : ∀ i j, i ≠ j → d + ε ≤ G.edgeDensity (s i) (s j)) :
    ∃ f : β → α, Function.Injective f ∧ (∀ x, f x ∈ s (c x)) ∧
      ∀ x y, L.Adj x y → G.Adj (f x) (f y) := by sorry
