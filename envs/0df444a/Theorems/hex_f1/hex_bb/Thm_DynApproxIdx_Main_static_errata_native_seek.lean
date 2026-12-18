-- Prove2me | Theorems.hex_f1.hex_bb.Thm_DynApproxIdx_Main_static_errata_native_seek
-- name    : DynApproxIdx.Main.static_errata_native_seek
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T10:39:52.471331+00:00
-- url     : https://prove2.me/theorems/f1bb72af-01ba-5f7f-8cb5-45d67679c464
-- title:
--   Native weighted rank lookup for static errata
-- statement:
--   Prove a fixed 17-instruction loop implements StaticRank.seek over any positively weighted item list. For n items the serialized tree uses 10n+5 words. For a query and keys below the signed cutoff, the loop returns the absolute start and count in at most nine times the mathematical descent depth plus seven ticks, with intermediate preservation outside five registers. The image installation is functional, with timed native construction left open.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_77.hex_f9.Def_DynApproxIdx_Main_StaticRankDescent
open DynApproxIdx.Main DynApproxIdx.Main.StaticErrataOracleIndex
open DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.StaticRank
open DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

theorem DynApproxIdx.Main.static_errata_native_seek :
  (∀ (before after : OracleProgram) (exit : ℕ),
    s4b_AtO (before ++ (loop before.length exit).map Instruction.word ++ after)
      before.length (loop before.length exit)) ∧
  (∀ (P : OracleProgram) (corpus : Corpus) (b exit : ℕ),
    s4b_AtO P b (loop b exit) → ∀ (xs : List Item) (w p off : ℕ),
    1 ≤ w → 128 ≤ p → p + (10*xs.length+5) ≤ 2^w → off + mass xs < 2^w →
    (∀ i ∈ xs, 0 < i.2) → (∀ i ∈ xs, i.1 < 2^(w-1)) →
    let data := tapeOf w p off xs
    data.length = 10*xs.length+5 ∧ data.length ≤ 10*mass xs+5 ∧
      (∀ mem : ℕ → BitVec w, Tape (install mem p data) p data ∧
        ∀ j, j < p ∨ p + data.length ≤ j → install mem p data j = mem j) ∧
      ∀ m : ℕ → BitVec w, Tape m p data → ∀ q < 2^(w-1),
        let ans := seek q (annotate (treeOf xs))
        ans.steps ≤ Nat.log 2 (mass xs)+1 ∧
          ContinueAt P corpus b q p m (9*ans.steps+7) (Goal exit (off+ans.start) ans.count)) := by sorry
