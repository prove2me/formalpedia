-- Prove2me | Theorems.hex_e4.hex_3b.Thm_PaperI_Split_ofEquiv_E_inr_eq_inl_iff
-- name    : PaperI.Split.ofEquiv.E_inr_eq_inl_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:45:49.06589+00:00
-- url     : https://prove2.me/theorems/e43b3a71-aed4-4ccf-a4bc-4f59af74d484
-- title:
--   of Equiv: E inr eq inl iff
-- statement:
--   The of Equiv construction uses the E inr eq inl iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L237-L238
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L237-L238

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {p m : ℕ} (E : Fin p ⊕ Fin m ≃ V)
variable {G E}
variable (hcl : ∀ i j : Fin p, i ≠ j → G.Adj (E (Sum.inl i)) (E (Sum.inl j)))
variable (hind : ∀ a b : Fin m, ¬ G.Adj (E (Sum.inr a)) (E (Sum.inr b)))
open PaperI.Split PaperI.Split.ofEquiv
omit [Fintype V] [DecidableEq V]

theorem PaperI.Split.ofEquiv.E_inr_eq_inl_iff (i : Fin p) (v : Fin m) : E (Sum.inr v) = E (Sum.inl i) ↔ False := by sorry
