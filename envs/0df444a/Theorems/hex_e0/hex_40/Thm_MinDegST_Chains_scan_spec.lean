-- Prove2me | Theorems.hex_e0.hex_40.Thm_MinDegST_Chains_scan_spec
-- name    : MinDegST.Chains.scan_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T21:43:09.34079+00:00
-- url     : https://prove2.me/theorems/e040415d-0c2e-5995-914d-cfa6f732ed2d
-- title:
--   Initial queue of the reverse search
-- statement:
--   `scan` examines every graph edge in both directions and queues, at distance 2, each region that has a terminal edge, establishing the queue invariant within $100m+10$ steps.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 16.1

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram

set_option autoImplicit false

namespace MinDegST.Chains

open MinDegST.RAM MinDegST.Enc Function

theorem scan_spec {D : Data} {reg pc : ℕ → ℕ} {H lo free V : ℕ}
    (g : Good D reg pc) (L : Layout D H lo free V) {σ : Regs}
    (s : Stat D reg pc H lo free σ) {aEs : ℕ} (h17 : σ 17 = (aEs : ℤ))
    (hin : Seg σ aEs (pairs D.es)) (h100 : 100 ≤ aEs) (haH : aEs + 2 * D.es.length ≤ H)
    (hz : ∀ a, H + 8 * D.n ≤ a → a < H + 15 * D.n → σ a = 0) :
    Runs V scan σ (fun t σ' => t ≤ 100 * D.es.length + 10 ∧
      (∃ T ord, BQ D reg pc H T ord σ' ∧ Two D T ord ∧
        (∀ w < D.n, ∀ z ∈ nbr D.es w, Term D reg w z → T.dist (D.n + reg w - 1) ≠ 0)) ∧
      SFrame D.n H σ σ') := by sorry

end MinDegST.Chains
