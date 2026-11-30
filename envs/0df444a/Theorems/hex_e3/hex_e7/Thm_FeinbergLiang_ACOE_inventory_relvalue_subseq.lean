-- Prove2me | Theorems.hex_e3.hex_e7.Thm_FeinbergLiang_ACOE_inventory_relvalue_subseq
-- name    : FeinbergLiang.ACOE.inventory_relvalue_subseq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:16:49.886821+00:00
-- url     : https://prove2.me/theorems/e3e7dc33-f8cb-5941-ac92-cc72d0beab58
-- title:
--   Convergent subsequence of inventory relative value functions
-- statement:
--   Let $\alpha_n\uparrow1$ be nonnegative discount factors with $\alpha_1>\alpha^*$. There are a subsequence $\alpha_{n_k}$ and a finite $\ell$ with $(1-\alpha_{n_k})m_{\alpha_{n_k}}\to\ell$, such that the function $\tilde u$ of (2.5) for the subsequence is finite, continuous and $K$-convex, and $u_{\alpha_{n_k}}\to\tilde u$ pointwise and uniformly on compact sets.
--
--   This is Theorem 3.2(i) for the inventory problem together with the $K$-convexity of $\tilde u$ (Theorem 4.5).
-- source:
--   Feinberg–Liang 2022, Theorem 3.2(i), Lemma 3.3, Theorem 4.5, pp. 573–580 (Feinberg–Liang 2022, On the optimality equation for average cost MDPs and its validity for inventory control, Ann. Oper. Res. 317, https://arxiv.org/abs/1609.08252)

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace FeinbergLiang.ACOE

theorem inventory_relvalue_subseq (D : InventoryData) (α : ℕ → ℝ) (hα : IsDiscountSeq α)
    (hα0 : alphaStar D < (α 0 : EReal)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ℓ : ℝ≥0∞, ℓ ≠ ⊤ ∧
      Tendsto (fun k => ENNReal.ofReal (1 - α (ψ k)) * mDisc (inventoryMDP D) (α (ψ k)))
        atTop (𝓝 ℓ) ∧
      (∀ x, uTilde (inventoryMDP D) (α ∘ ψ) x ≠ ⊤) ∧
      (∀ x, Tendsto (fun k => uRel (inventoryMDP D) (α (ψ k)) x) atTop
        (𝓝 (uTilde (inventoryMDP D) (α ∘ ψ) x))) ∧
      (∀ C : Set ℝ, IsCompact C →
        TendstoUniformlyOn (fun k x => (uRel (inventoryMDP D) (α (ψ k)) x).toReal)
          (fun x => (uTilde (inventoryMDP D) (α ∘ ψ) x).toReal) atTop C) ∧
      Continuous (fun x => (uTilde (inventoryMDP D) (α ∘ ψ) x).toReal) ∧
      KConvex D.K (fun x => (uTilde (inventoryMDP D) (α ∘ ψ) x).toReal) := by sorry

end FeinbergLiang.ACOE
