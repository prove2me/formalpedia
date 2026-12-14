-- Prove2me | Theorems.hex_f6.hex_9b.Thm_Prove2MeByrneTaitNonnormalSidon_explicit_density
-- name    : Prove2MeByrneTaitNonnormalSidon.explicit_density
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T06:13:17.221559+00:00
-- url     : https://prove2.me/theorems/f69b963c-a65f-57d5-a5f8-09a1225cd8b1
-- title:
--   Explicit density bound in any finite group with an abelian subgroup
-- statement:
--   Let H have index h≥2 in a finite group Γ, and let A have size m>h with injective ordered k-fold multiplication, k≥2. Then m^k/|Γ| is at most the reciprocal of 1+((1−h/m)/(h−1))^k. [Original source](https://arxiv.org/abs/2509.07750) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/byrne-tait-odd-sidon/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/byrne-tait-odd-sidon/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/ByrneTaitOddSidon.lean)
-- source:
--   Byrne and Tait, concluding Question (2) in arXiv v1 and Question (1) in the journal, https://arxiv.org/abs/2509.07750

import Definitions.hex_ef.hex_bb.Def_Prove2MeByrneTaitNonnormalSidon

open Prove2MeByrneTaitNonnormalSidon

open scoped BigOperators

theorem Prove2MeByrneTaitNonnormalSidon.explicit_density {Γ : Type*} [Group Γ] [Fintype Γ] (H : Subgroup Γ)
    (hAbl : ∀ a b : H, a*b=b*a) (k : ℕ) (hk : 2 ≤ k) (A : Finset Γ)
    (hh : 2 ≤ H.index) (hm : H.index < A.card) (hS : Sidon A k) :
    let h := (H.index : ℝ)
    let m := (A.card : ℝ)
    m^k/(Fintype.card Γ : ℝ) ≤ (1+((1-h/m)/(h-1))^k)⁻¹ := by sorry
