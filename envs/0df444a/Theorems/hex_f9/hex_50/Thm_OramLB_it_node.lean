-- Prove2me | Theorems.hex_f9.hex_50.Thm_OramLB_it_node
-- name    : OramLB.it_node
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-11T23:26:02.07625+00:00
-- url     : https://prove2.me/theorems/f950c4cb-d967-51a3-a9c9-5a6d4ec2033f
-- title:
--   Information transfer at one node
-- statement:
--   **Information transfer at one node** (LN Lemmas 1–2; JLN Lemmas 1–2, generic form). Let `D` be an oblivious cell-probe data structure for a problem `P`, with `w`-bit cells, at most `2 ^ w` addresses, `m` bits of client memory and `r`-bit outputs, failure probability at most `1/32` and advantage at most `1/4` against the information-transfer tests on sequences of `2 ^ k` operations. Fix an internal node `(d, j)`. Suppose a family `plant b` of sequences, indexed by `b : Fin L → Out`, agrees outside the node's left subtree, and its right subtree contains `L` distinct queries `σ l` whose correct answers are `b l`. If `X = r·L` satisfies `16 m ≤ X` and `1024 ≤ X`, then on *every* sequence `y` of `2 ^ k` operations the expected number of probes assigned to the node is at least `X / (200 w)`.
-- source:
--   Larsen–Nielsen, CRYPTO 2018, https://eprint.iacr.org/2018/423; Jacob–Larsen–Nielsen, SODA 2019, https://arxiv.org/abs/1810.10635

import Mathlib
import Definitions.hex_05.hex_64.Def_OramLB

namespace OramLB

/-- **Information transfer at one node** (LN Lemmas 1–2; JLN Lemmas 1–2, generic form).
Let `D` be an oblivious cell-probe data structure for a problem `P`, with `w`-bit cells,
at most `2 ^ w` addresses, `m` bits of client memory and `r`-bit outputs, failure
probability at most `1/32` and advantage at most `1/4` against the information-transfer
tests on sequences of `2 ^ k` operations. Fix an internal node `(d, j)`. Suppose a family
`plant b` of sequences, indexed by `b : Fin L → Out`, agrees outside the node's left
subtree, and its right subtree contains `L` distinct queries `σ l` whose correct answers
are `b l`. If `X = r·L` satisfies `16 m ≤ X` and `1024 ≤ X`, then on *every* sequence `y`
of `2 ^ k` operations the expected number of probes assigned to the node is at least
`X / (200 w)`. -/
theorem it_node {R Op Addr Cell State Out : Type} [Fintype R] [Nonempty R]
    [Fintype Addr] [DecidableEq Addr] [Fintype Cell] [Fintype State] [Fintype Out]
    (D : DS R Op Addr Cell State Out) (P : Problem Op Out) (k m w r d j L : ℕ)
    (hw : 1 ≤ w) (hCell : Fintype.card Cell = 2 ^ w) (hAddr : Fintype.card Addr ≤ 2 ^ w)
    (hState : Fintype.card State ≤ 2 ^ m) (hOut : Fintype.card Out = 2 ^ r)
    (hcorr : Correct D P (2 ^ k) (1 / 32)) (hsec : ITSecure D k (1 / 4))
    (hd : d < k) (hj : j < 2 ^ d)
    (plant : (Fin L → Out) → List Op) (hlen : ∀ b, (plant b).length = 2 ^ k)
    (hfix : ∀ b b' i, ¬ (j * 2 ^ (k - d) ≤ i ∧ i < j * 2 ^ (k - d) + 2 ^ (k - d - 1)) →
      (plant b)[i]? = (plant b')[i]?)
    (σ : Fin L → ℕ) (hσinj : Function.Injective σ)
    (hσ : ∀ l, j * 2 ^ (k - d) + 2 ^ (k - d - 1) ≤ σ l ∧ σ l < (j + 1) * 2 ^ (k - d))
    (hq : ∀ b l, ∃ op, (plant b)[σ l]? = some op ∧ P.isQuery op)
    (hans : ∀ b l, P.spec ((plant b).take (σ l + 1)) = b l)
    (hX1 : 16 * m ≤ r * L) (hX2 : 1024 ≤ r * L)
    (y : List Op) (hy : y.length = 2 ^ k) :
    ((r * L : ℕ) : ℝ) / (200 * w) ≤ uexp R (fun ρ => (itCount k d j (D.pattern ρ y) : ℝ)) := by
  sorry

end OramLB
