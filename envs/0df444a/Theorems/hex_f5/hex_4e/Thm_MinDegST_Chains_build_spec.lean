-- Prove2me | Theorems.hex_f5.hex_4e.Thm_MinDegST_Chains_build_spec
-- name    : MinDegST.Chains.build_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T21:43:08.941051+00:00
-- url     : https://prove2.me/theorems/f54e5069-ba1f-54f5-9907-eae6648e059f
-- title:
--   Building adjacency lists and degrees
-- statement:
--   `build` adds the $m$ edges stored at a given address to linked adjacency lists and to a degree array, within $40m+10$ steps, using $4m$ fresh cells.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 16.1

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram

set_option autoImplicit false

namespace MinDegST.Chains

open MinDegST.RAM MinDegST.Enc Function

theorem build_spec {V : ℕ} {σ : Regs} {hr dr pr cr n hd dg P lo free : ℕ} {es : List (ℕ × ℕ)}
    {g : ℕ → List ℕ} {f : ℕ → ℕ}
    (hreg : hr < 34 ∧ dr < 34 ∧ pr < 34 ∧ cr < 34)
    (h10 : σ 10 = ((1 : ℕ) : ℤ)) (e1 : σ hr = (hd : ℤ)) (e2 : σ dr = (dg : ℤ))
    (e3 : σ pr = (P : ℤ)) (e4 : σ cr = (es.length : ℤ)) (h34 : σ 34 = (free : ℤ))
    (hin : Seg σ P (pairs es)) (hlt : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hl : Lists σ hd n lo free g) (hdg : Arr σ dg n f)
    (hP : 100 ≤ P) (hPhd : P + 2 * es.length ≤ hd) (hPdg : P + 2 * es.length ≤ dg)
    (hhd : 100 ≤ hd) (hdg1 : 100 ≤ dg) (hlo : hd + n ≤ lo) (hdlo : dg + n ≤ lo)
    (hdis : hd + n ≤ dg ∨ dg + n ≤ hd) (hlf : lo ≤ free)
    (hf : ∀ v < n, f v ≤ free) (hV : 2 * free + 6 * es.length + 10 ≤ V) :
    Runs V (build hr dr pr cr) σ (fun t σ' => t ≤ 40 * es.length + 10 ∧
      Lists σ' hd n lo (free + 4 * es.length) (nbrFrom g es) ∧
      Arr σ' dg n (fun v => f v + (nbr es v).length) ∧
      σ' 34 = ((free + 4 * es.length : ℕ) : ℤ) ∧ BFrame hd n dg free σ σ') := by sorry

end MinDegST.Chains
