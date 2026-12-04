-- Prove2me | Theorems.hex_fe.hex_fd.Thm_MinDegST_RAM_writeOut_spec
-- name    : MinDegST.RAM.writeOut_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T11:02:33.70944+00:00
-- url     : https://prove2.me/theorems/fefd9b32-254c-5f2c-87ad-b80fbf74a377
-- title:
--   Specification of the output program
-- statement:
--   Let the registers be bounded by `V` in absolute value, with register $1$ equal to $O$, register $O$ equal to $c$, $O \ge 64$, $c + 32 < O$ and $O + c + 40 \le V$. Then `writeOut` terminates within $6c+120$ steps, after which register $0$ is $c$ and register $j$ holds the original register $O+j$ for $1 \le j \le c$. The statement is in continuation form.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 17.5

import Mathlib.Logic.Function.Basic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt

namespace MinDegST.RAM

theorem writeOut_spec {V : ℕ} (σ : Regs) (O c : ℕ) (h1 : σ 1 = O) (hc : σ O = c) (hO : 64 ≤ O)
    (hOc : c + 32 < O) (hb : Bounded V σ) (hV : O + c + 40 ≤ V) (Q : ℕ → Regs → Prop)
    (hQ : ∀ k, ∀ σ' : Regs, k ≤ 6 * c + 120 → σ' 0 = c →
      (∀ j, 1 ≤ j → j ≤ c → σ' j = σ (O + j)) → Q k σ') :
    Runs V writeOut σ Q := by sorry

end MinDegST.RAM
