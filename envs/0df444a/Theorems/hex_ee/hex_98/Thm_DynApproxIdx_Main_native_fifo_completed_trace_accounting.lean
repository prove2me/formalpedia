-- Prove2me | Theorems.hex_ee.hex_98.Thm_DynApproxIdx_Main_native_fifo_completed_trace_accounting
-- name    : DynApproxIdx.Main.native_fifo_completed_trace_accounting
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:18:05.795705+00:00
-- url     : https://prove2.me/theorems/ee983b0b-759a-535d-866b-e1ff5aa4072f
-- title:
--   Lift phase-local memory bounds to every tick of a matched native execution
-- statement:
--   A precise current-operation memory charge and the measured retired bank at its phase of origin imply the full compiler memory specification, including arbitrary finite prefixes of all earlier operations. The constant multiplying the live and background source budgets in the precise charge remains one. The coarse trace constant is uniform in the operation history, word width and approximation threshold.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Bootstrap accounting in the phased transformation.

import Definitions.hex_b1.hex_11.Def_DynApproxIdx_Main_PhaseOperationCharges

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

theorem native_fifo_completed_trace_accounting (c:ℝ) (e cap:ℕ) (hc:1<c) (boot:ResidentChargeOn c e cap (fun j=>j=0))
    (localBound:∀ (K:ℝ) (d:ℕ) (R:Program),0<K → SourceLimit c e K d R → ∃ (D:ℝ) (cw:ℕ),0≤D ∧
      ∀ k:ℕ,1≤k → ∀ σ:List Op,ValidSeq σ → ∀ w,cw*widthReq k σ≤w → ∀ j≤σ.length,0<j →
      CurrentCopies k σ d w j → let A:=liveScript k σ j;let B:=backgroundScript k σ j
      let s:=prefixSize k σ A.start;let t:=prefixSize k σ B.start;let b:=retiringScale k σ B.start
      let L:=program R cap (initialSteps K);∀ ω v,DemandMatches (demand R cap (initialSteps K) k σ j w) ω v → lanesFinish R k d w v →
      let m:=retiredCells L ω k σ B.start
      (m:ℝ)≤K*b*scaleWork c e k b ∧
      ∀ S T:ℝ,SourceJobCells R (laneWords A.tag v) k s A.history S → SourceJobCells R (laneWords B.tag v) k t B.history T →
      ∀ st,bankStart L ω [k] (σ.map Op.words) j=some st → ∀ a,(∀ u<a,¬BankCompleted L (bankRun L ω st u)) →
        ((bankRun L ω st a).cells.support.card:ℝ)≤D*(1+(nAt k σ j:ℝ))+S+T+((m-sweptSlots m (phaseLength t) (j-1-B.start):ℕ):ℝ)) :
    ResidentChargeOn c e cap (fun j=>0<j) := by sorry
end DynApproxIdx.Main
