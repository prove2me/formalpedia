-- Prove2me | Theorems.hex_dd.hex_76.Thm_MinDegST_Red_reduction_prog_spec
-- name    : MinDegST.Red.reduction_prog_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T17:28:37.74771+00:00
-- url     : https://prove2.me/theorems/dd764f1b-22db-5ac9-b856-04d94bf9a732
-- title:
--   Specification of the degree-reduction program on one region
-- statement:
--   Let the input consist of $n$, $k$, a node $u$, the nodes of a region with their forest degrees, the region's graph edges and forest edges, satisfying the local-data hypotheses (in particular $u$ is covered in every final state of the merging procedure), with zeros beyond the input and a value bound $V\ge 200(n+|I|)+2000$. Then the program terminates within $20000(\mathrm{size}(n)+2)(|vs|-1+|gs|+|fs|)+20000(|vs|+|gs|+|fs|+1)$ steps, and there is a recorded history of the merging procedure ending in a final state such that, for the tree $Z$ of nodes reduced when $u$ is reduced, the output lists the recorded edges of the non-slack nodes of $Z$ followed by the forest edges not deleted by the swaps.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 14.4

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_23.hex_9b.Def_MinDegST_ReductionProgram

set_option autoImplicit false

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

theorem reduction_prog_spec {V n k u r : ℕ} {vs : List ℕ} {pr dep dF : ℕ → ℕ} {gs fs : List (ℕ × ℕ)}
    {path : ℕ → ℕ → Finset ℕ} (h : Loc n k u r vs pr dep dF gs fs path) (I : List ℕ)
    (hI : I = input4 n k u vs dF gs fs) (σ : Regs) (h0 : σ 0 = (I.length : ℤ)) (hseg : Seg σ 1 I)
    (hzero : ∀ a, I.length < a → σ a = 0) (hb : Bounded V σ)
    (hV : 200 * (n + I.length) + 2000 ≤ V) :
    Runs V prog σ (fun t σ' =>
      t ≤ 20000 * (Nat.size n + 2) * (vs.length - 1 + gs.length + fs.length) +
        20000 * (vs.length + gs.length + fs.length + 1) ∧
      ∃ (X Y A : ℕ → ℕ) (Q : Finset (Finset ℕ)),
        Hist (eadj gs) path pr (init vs.toFinset (fun v => dF v ≤ k)) X Y A Q ∧
        Outcome (eadj gs) path (init vs.toFinset (fun v => dF v ≤ k)) Q ∧
        ∀ Z, RTree (fun v => dF v ≤ k) X Y u Z → ∀ (_ : Z.Nodup), ∃ D : List ℕ, D.Perm Z ∧
          ∀ out, out = pairs (adds (fun v => dF v ≤ k) X Y D) ++
              pairs (kept (mark (fun v => dF v ≤ k) A D) fs) →
            σ' 0 = (out.length : ℤ) ∧ Seg σ' 1 out) := by sorry

end MinDegST.Red
