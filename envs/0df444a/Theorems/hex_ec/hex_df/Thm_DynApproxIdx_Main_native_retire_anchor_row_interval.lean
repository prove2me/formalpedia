-- Prove2me | Theorems.hex_ec.hex_df.Thm_DynApproxIdx_Main_native_retire_anchor_row_interval
-- name    : DynApproxIdx.Main.native_retire_anchor_row_interval
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:32:52.476569+00:00
-- url     : https://prove2.me/theorems/ecdf208e-26a7-5d3c-9c29-a40c4622531e
-- title:
--   Delete every physical row of one anchor interval on the native RAM
-- statement:
--   A caller supplies an inclusive lower row and exclusive upper row. The actual program removes precisely the currently live rows in that interval from the chosen prepared range plane. Its cost is constant plus the number of deleted rows times the squared plane height. It preserves outside tables, all immutable anchor identifiers and caller I/O.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, retirement of the Cartesian products assigned to a frozen anchor.

import Definitions.hex_47.hex_bd.Def_DynApproxIdx_Main_AnchorRowRetirement

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas DynApproxIdx.Main.BuildingRangeTables DynApproxIdx.Main.AnchorPlaneRows DynApproxIdx.Main.RectangleWitness DynApproxIdx.Main.AnchorPlaneOperations DynApproxIdx.Main.AnchorRowRetirement

theorem native_retire_anchor_row_interval :
    ∃D:ℕ,∀ (pts:Points) (active:Set ℕ) (r len base bank σ:ℕ) (s:NatState),
      AnchorPlaneOperations.Ready base bank s pts active → BoundedWords (pointWords pts) σ →
      base<cap σ → bank<cap σ → s.mem 59=base → s.mem 58=bank → s.mem 60=r → s.mem 61=r+len →
      active ⊆ {i | i<pts.length} → r+len ≤ pts.length → Set.Ico r (r+len) ⊆ active →
      ∃ (n:ℕ) (v:NatState),BEval (cap σ) AnchorRowRetirement.retire s n v ∧ n ≤ 1+len*(3+D*(H pts.length)^2) ∧
        AnchorPlaneOperations.Ready base bank v pts (active \ Set.Ico r (r+len)) ∧ v.mem 60=r+len ∧ v.mem 61=r+len ∧
        v.mem 59=base ∧ v.mem 58=bank ∧ v.input=s.input ∧ v.output=s.output ∧
        (∀j,Untouched base bank j → j≠60 → v.mem j=s.mem j) ∧
        ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
          (8*(AnchorRowRetirement.retire.degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc (AnchorRowRetirement.retire.emit.code pc) →
          Matches s (view st) → ∃ j,j ≤ (AnchorRowRetirement.retire.emit.size+2)*n ∧ (run P ω st j).pc=pc+AnchorRowRetirement.retire.emit.size ∧
            Matches v (view (run P ω st j)) ∧ (∀i<j,¬IsCompleted P (run P ω st i)) ∧
            ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by sorry
end DynApproxIdx.Main
