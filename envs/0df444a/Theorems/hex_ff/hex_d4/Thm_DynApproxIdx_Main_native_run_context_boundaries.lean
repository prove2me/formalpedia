-- Prove2me | Theorems.hex_ff.hex_d4.Thm_DynApproxIdx_Main_native_run_context_boundaries
-- name    : DynApproxIdx.Main.native_run_context_boundaries
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:24:23.754611+00:00
-- url     : https://prove2.me/theorems/ffd4139e-03dc-5790-8964-7b10b507ba35
-- title:
--   Sixteen RAM instructions return the exact endpoints of both bounded anchor strings
-- statement:
--   A single forward token scan emits exactly one more boundary than the number of runs. Given the run rank, radius, total rank and table base, at most 16 ordinary RAM instructions determine both original-letter endpoints of the concrete local anchor strings. Every execution preserves input, output, coins and all addresses outside its four written scratch registers at every intermediate step.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 7 and 9. Native original-letter boundaries for the local strings indexed by a physical parse anchor.

import Definitions.hex_59.hex_e6.Def_DynApproxIdx_Main_NativeRunContext

namespace DynApproxIdx.Main

open PMEdits.Main

theorem native_run_context_boundaries (s : List ParseSymbol) :
    (runBoundaryWords s).length=tokenRunRank s s.length+1 ∧
    (∀ j ≤ tokenRunRank s s.length, (runBoundaryWords s)[j]?=some (fragmentSpelling (s.take (tokenRunBegin s j))).length) ∧
    ∀ (i radius w reg entry done base : ℕ) (R : DynBrooks.Program) (ω : ℕ → BitVec w) (c : DynBrooks.Config w),
      i<s.length → c.pc=entry → (∀ j<16, R[entry+j]?=(runContextProgram reg entry done)[j]?) →
      c.mem (reg+0)=BitVec.ofNat w (tokenRunRank s i) → c.mem (reg+1)=BitVec.ofNat w radius →
      c.mem (reg+2)=BitVec.ofNat w (tokenRunRank s s.length) → c.mem (reg+3)=BitVec.ofNat w base →
      (∀ j < (runBoundaryWords s).length, c.mem (base+j)=BitVec.ofNat w ((runBoundaryWords s)[j]?.getD 0)) →
      reg+8 ≤ base → base+tokenRunRank s s.length < 2^w → (fragmentSpelling s).length < 2^w →
      tokenRunRank s i+radius+1 < 2^(w-1) → tokenRunRank s s.length < 2^(w-1) →
      ∃ (n : ℕ), n ≤ 16 ∧
        let d:=DynBrooks.run R ω c n
        d.pc=done ∧ (∀ t<n, ¬DynBrooks.IsCompleted R (DynBrooks.run R ω c t)) ∧
        (d.mem (reg+5)).toNat=(fragmentSpelling (s.take (localRunLeft s i radius))).length ∧
        (d.mem (reg+6)).toNat=(fragmentSpelling (s.take (localRunRight s i radius+1))).length ∧
        let center:=(fragmentSpelling (s.take (i+1))).length
        (frag (fragmentSpelling s) (d.mem (reg+5)).toNat center,
          frag (fragmentSpelling s) center (d.mem (reg+6)).toNat)=runAnchorWords s i radius ∧
        ∀ t ≤ n, let b:=DynBrooks.run R ω c t
          b.input=c.input ∧ b.output=c.output ∧ b.coinPos=c.coinPos ∧
          ∀ j, j<reg+4 ∨ reg+8 ≤ j → b.mem j=c.mem j := by sorry

end DynApproxIdx.Main
