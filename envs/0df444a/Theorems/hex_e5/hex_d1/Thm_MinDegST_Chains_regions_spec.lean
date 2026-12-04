-- Prove2me | Theorems.hex_e5.hex_d1.Thm_MinDegST_Chains_regions_spec
-- name    : MinDegST.Chains.regions_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T21:43:09.438156+00:00
-- url     : https://prove2.me/theorems/e5d1e9bc-a6c6-5df8-9375-384467582bdc
-- title:
--   Parsing the encoded family of regions
-- statement:
--   `regions` turns the encoded family of disjoint node regions into a code array ($j+1$ for a node of region $j$, $0$ for a node in no region) and records where each region's block starts, in time linear in the length of the encoding.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 16.1

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram

set_option autoImplicit false

namespace MinDegST.Chains

open MinDegST.RAM MinDegST.Enc Function

theorem regions_spec {V n H fa : ℕ} {σ : Regs} {rg : List (List ℕ)}
    (h10 : σ 10 = ((1 : ℕ) : ℤ)) (h21 : σ 21 = ((H + n : ℕ) : ℤ))
    (h25 : σ 25 = ((H + 5 * n : ℕ) : ℤ)) (h36 : σ 36 = (fa : ℤ))
    (hfam : Seg σ fa (famEnc rg)) (hlt : ∀ S ∈ rg, ∀ v ∈ S, v < n)
    (hdis : ∀ i j (hi : i < rg.length) (hj : j < rg.length) v, v ∈ rg[i] → v ∈ rg[j] → i = j)
    (hq : rg.length ≤ n)
    (hzero : Arr σ (H + n) n (fun _ => 0))
    (hH : 100 ≤ H) (hfaH : fa + (famEnc rg).length ≤ H) (hfa : 100 ≤ fa)
    (hV : H + 6 * n + (famEnc rg).length + 10 ≤ V) :
    Runs V regions σ (fun t σ' => t ≤ 20 * (famEnc rg).length + 10 ∧
      (∃ reg, RegCode rg reg ∧ Arr σ' (H + n) n reg) ∧
      (∀ i < rg.length, σ' (H + 5 * n + i) = ((fa + off rg i : ℕ) : ℤ)) ∧
      σ' 61 = ((fa + (famEnc rg).length : ℕ) : ℤ) ∧
      (∀ a, (a < 60 ∨ 69 ≤ a) → (a < H + n ∨ H + 2 * n ≤ a) →
        (a < H + 5 * n ∨ H + 6 * n ≤ a) → σ' a = σ a)) := by sorry

end MinDegST.Chains
