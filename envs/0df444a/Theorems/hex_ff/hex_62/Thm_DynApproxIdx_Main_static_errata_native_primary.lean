-- Prove2me | Theorems.hex_ff.hex_62.Thm_DynApproxIdx_Main_static_errata_native_primary
-- name    : DynApproxIdx.Main.static_errata_native_primary
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T10:49:43.64586+00:00
-- url     : https://prove2.me/theorems/ff624f13-7648-5211-8e15-af53950aaab6
-- title:
--   Native direct intervals in the weighted errata traversal
-- statement:
--   Prove the 34-instruction program appends exactly the two possible direct intervals of the current state in at most nine times the logarithmic depth plus 22 machine steps. It uses a serialized rank index and supplied LCP and length registers, skipping empty ranges and preserving protected cells throughout. This does not include recursive correction branches.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_d3.hex_94.Def_DynApproxIdx_Main_StaticDirectOutput
open DynApproxIdx.Main DynApproxIdx.Main.StaticErrataOracleIndex
open DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.StaticRank
open DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.StaticErrataOracleIndex.S2
open DynBrooks (Config)

theorem DynApproxIdx.Main.static_errata_native_primary :
  (∀ (before after : OracleProgram) (exit : ℕ),
    s4b_AtO (before ++ (directCode before.length exit).map Instruction.word ++ after)
      before.length (directCode before.length exit)) ∧
  (∀ (P : OracleProgram) (corpus : Corpus) (b exit : ℕ),
    s4b_AtO P b (directCode b exit) →
    ∀ (db : List Entry) (pat : Word) (off w p : ℕ) (x : Config w),
    1 ≤ w → 128 ≤ p → p + (10*db.length+5) ≤ 2^w →
    off + db.length < 2^(w-1) → pat.length < 2^(w-1) → (Fast.ref db).length < 2^(w-1) →
    x.pc = b → Ready x.mem (Fast.cut db pat) x → (x.mem 1).toNat = p →
    (x.mem 11).toNat = pat.length → (x.mem 12).toNat = off+db.length →
    Tape x.mem p (tapeOf w p off (weights (Fast.groups db))) →
    ∃ y, Sends P corpus protectedCell x y (9*Fast.depth db.length+22)
      (encode (shiftBy off (Fast.primary db pat))) ∧ y.pc = exit) := by sorry
