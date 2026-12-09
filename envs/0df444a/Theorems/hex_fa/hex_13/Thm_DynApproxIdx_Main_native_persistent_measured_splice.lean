-- Prove2me | Theorems.hex_fa.hex_13.Thm_DynApproxIdx_Main_native_persistent_measured_splice
-- name    : DynApproxIdx.Main.native_persistent_measured_splice
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:25:07.018478+00:00
-- url     : https://prove2.me/theorems/fa135613-7640-5bef-80de-6dad83908f1e
-- title:
--   Persistent measured parse-row splice and both physical cache repairs
-- statement:
--   For every balanced input pair, the fixed linked program returns precisely the cut-and-replace sequence. It preserves all earlier source and companion data, exposes the new root and its persistent ready set, respects the arena boundary, and also handles the empty result. If the pending replacement occupies at most the square of the logarithmic height parameter and the scan depth is at most twice that parameter, the command count is bounded by 120000 times its cube.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_ee.hex_d0.Def_DynApproxIdx_Main_NativeMeasuredSplice

namespace DynApproxIdx.Main

open DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.RangeTree.RAM DynBrooks

theorem native_persistent_measured_splice (mode : NativeNumericFormation.Pass) (a : Arena) (lo top : ℕ) (x y : Table) (i n : ℕ) (old : Finset ℕ) :
    (NativeMeasuredSplice.program mode).room ∧
    (∀s : NatState,Input mode a lo top x y i n old s →
      ∃ k w d done,BEval a.R (NativeMeasuredSplice.program mode) s k d ∧ k ≤ NativeMeasuredSplice.time a x y i n (top-lo) ∧ w ≤ spliceWords x y i n ∧ old ⊆ done ∧
        NativeMeasuredSplice.Result mode a top w (splice orderOps x i n y) done d ∧ d.input=s.input ∧ d.output=s.output ∧
        ∀j,¬touched a lo (top+w) j → d.mem j=s.mem j) ∧
    (∀ (σ w : ℕ),a.R=cap σ → 8*((NativeMeasuredSplice.program mode).degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc ((NativeMeasuredSplice.program mode).emit.code pc) →
      Input mode a lo top x y i n old (SignatureArena.observe c) →
      ∃ steps words done,steps ≤ ((NativeMeasuredSplice.program mode).emit.size+2)*NativeMeasuredSplice.time a x y i n (top-lo) ∧ words ≤ spliceWords x y i n ∧ old ⊆ done ∧
        let out:=run P ω c steps
        out.pc=pc+(NativeMeasuredSplice.program mode).emit.size ∧ NativeMeasuredSplice.Result mode a top words (splice orderOps x i n y) done (SignatureArena.observe out) ∧
        out.input=c.input ∧ out.output=c.output ∧ (∀j,Outside 64 j → ¬touched a lo (top+words) j → out.mem j=c.mem j) ∧
        (∀q,q<steps → ¬IsCompleted P (run P ω c q)) ∧ ∀ q ≤ steps,(run P ω c q).coinPos=c.coinPos) ∧
    (Sound orderOps x → Sound orderOps y → let L:=Nat.log 2 (optCount x+optCount y+1)+1
      NativeMeasuredSplice.time a x y i n (top-lo) ≤ 1700*L^2+(2*a.heightBound+1)*(11*((top-lo)+1100*L^2)+4)+48*((top-lo)+1100*L^2)+18 ∧
      (top-lo≤L^2 → a.heightBound≤2*L → NativeMeasuredSplice.time a x y i n (top-lo) ≤ 120000*L^3)) := by sorry

end DynApproxIdx.Main
