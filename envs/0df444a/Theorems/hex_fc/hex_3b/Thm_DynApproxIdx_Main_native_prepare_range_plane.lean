-- Prove2me | Theorems.hex_fc.hex_3b.Thm_DynApproxIdx_Main_native_prepare_range_plane
-- name    : DynApproxIdx.Main.native_prepare_range_plane
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:15:47.184709+00:00
-- url     : https://prove2.me/theorems/fc3bf015-0348-5337-b29d-ac71dbb34eb3
-- title:
--   Build a decremental range plane from generated coordinate columns in a shared heap
-- statement:
--   A single native subroutine sorts the generated point columns and constructs the entire deletion-ready tree for the selected table. It preserves the caller’s input, output and every other table. A uniform instruction bound is a constant times one plus the number of points times one plus the logarithmic height.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, preprocessing the independent rectangle-reporting planes.

import Definitions.hex_83.hex_cf.Def_DynApproxIdx_Main_BuildingRangeTables

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas DynApproxIdx.Main.BuildingRangeTables

theorem native_prepare_range_plane :
    ∃ B:ℕ,∀ (pts:Points) (base bank σ w pc:ℕ) (s t:NatState) (P:Program)
      (ω:ℕ→BitVec w) (st:Config w), BoundedWords (pointWords pts) σ → Columns s.mem pts →
      base<cap σ → bank<cap σ → (8*((embedCmd prepare).degree+1))*Nat.clog 2 (σ+3) ≤ w →
      st.pc=pc → At P pc ((embedCmd prepare).emit.code pc) → Matches t (view st) → Image base bank s t →
      ∃ (j:ℕ) (v q:NatState), j ≤ B*(pts.length+1)*H pts.length ∧
        (run P ω st j).pc=pc+(embedCmd prepare).emit.size ∧ Matches q (view (run P ω st j)) ∧
        Image base bank v q ∧ Layout v.mem pts {i | i<pts.length} ∧ v.input=s.input ∧ v.output=s.output ∧
        (∀other,other≠bank → ∀a,(run P ω st j).mem (cell base other a)=st.mem (cell base other a)) ∧
        (∀i<j,¬IsCompleted P (run P ω st i)) ∧
        ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by sorry
end DynApproxIdx.Main
