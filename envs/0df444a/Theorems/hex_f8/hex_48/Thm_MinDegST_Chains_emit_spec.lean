-- Prove2me | Theorems.hex_f8.hex_48.Thm_MinDegST_Chains_emit_spec
-- name    : MinDegST.Chains.emit_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T21:43:09.705169+00:00
-- url     : https://prove2.me/theorems/f848e306-8ec6-53df-bfe5-06471e5a96ea
-- title:
--   Output of the selected augmenting chains
-- statement:
--   Given certified search tables, `emit` writes the number of selected chains and then the chains, one for each entry region, selected while the running sum of distances stays at most $12n$. It takes at most $1100n+20$ steps; the chain data has length at most $36n$ and there are at most $2n$ chains.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 16.1

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram

set_option autoImplicit false

namespace MinDegST.Chains

open MinDegST.RAM MinDegST.Enc Function

theorem emit_spec {D : Data} {reg pc : ℕ → ℕ} {H V : ℕ} {ent : ℕ → ℕ} {T : Tab} {ord : List ℕ} {O : ℕ}
    (g : Good D reg pc) (L : ELay D H O V) {σ : Regs}
    (p : EPre D reg ent T ord H O σ) (cert : Cert D reg pc T ord)
    (h90 : σ 90 = (ord.length : ℤ)) :
    Runs V emit σ (fun t σ' => t ≤ 1100 * D.n + 20 ∧
      σ' O = ((sel (12 * D.n) T.dist 0 (entries D.n ent ord)).length : ℤ) ∧
      Seg σ' (O + 1) (flat D reg T (sel (12 * D.n) T.dist 0 (entries D.n ent ord))) ∧
      σ' 61 = ((O + 1 + (flat D reg T
        (sel (12 * D.n) T.dist 0 (entries D.n ent ord))).length : ℕ) : ℤ) ∧
      (flat D reg T (sel (12 * D.n) T.dist 0 (entries D.n ent ord))).length ≤ 36 * D.n ∧
      (sel (12 * D.n) T.dist 0 (entries D.n ent ord)).length ≤ 2 * D.n ∧
      EFr D H O σ σ') := by sorry

end MinDegST.Chains
