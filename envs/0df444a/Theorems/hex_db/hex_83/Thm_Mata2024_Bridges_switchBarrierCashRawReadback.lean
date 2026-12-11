-- Prove2me | Theorems.hex_db.hex_83.Thm_Mata2024_Bridges_switchBarrierCashRawReadback
-- name    : Mata2024.Bridges.switchBarrierCashRawReadback
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:58.173974+00:00
-- url     : https://prove2.me/theorems/db8303fd-9cbc-5999-a8a2-47c825a017d1
-- title:
--   Switch Barrier Cash Raw Readback
-- statement:
--   Switch Barrier Cash Raw Readback. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.switchBarrierCashRawReadback {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (b : E → ℝ) (hb : Barriers S b)
    (π : Policy Ω) (hπ : IsSwitchBarrier S i b x π)
    (B : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ) (L R : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ≥0∞)
    (hBR : ∀ (j : E) (u : ℝ) (Y : ℝ≥0→ℝ), Y 0 = 0 → IsCadlag Y →
        (0 < b j ∨ b j = 0 ∧ LocallyBoundedVariationOn Y univ) → ∀ T > (0:ℝ≥0),
        let y (s : ℝ) := if s < 0 then 0 else u+Y s.toNNReal
        let l (s : ℝ≥0) := if 0 < b j then Lst y (b j) (s : ℝ)
          else (variationOnFromTo Y univ 0 s+Y s)/2+max u 0
        let r (s : ℝ≥0) := if 0 < b j then Rst y (b j) (s : ℝ)
          else (variationOnFromTo Y univ 0 s-Y s)/2+max (-u) 0
        B j (T,u,Y) = u+Y T-leftLim (fun s : ℝ => l s.toNNReal) (T:ℝ)+leftLim (fun s : ℝ => r s.toNNReal) (T:ℝ) ∧
        L j (T,u,Y) = (∫⁻ s in Ico (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-S.q j*s)) ∂pathMeasure l) ∧
        R j (T,u,Y) = (∫⁻ s in Ico (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-S.q j*s)) ∂pathMeasure r)) :
    let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
    let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
    let state (p : U) (n : ℕ) := if n = 0 then i else (p.1 (n-1)).1
    let hold (p : U) (n : ℕ) := (p.1 n).2
    let drv (p : U) (n : ℕ) := p.2.1 (n,state p n)
    let mark (p : U) (n : ℕ) :=
      if h : state p n ≠ state p (n+1) then p.2.2 ⟨(n,state p n,state p (n+1)),h⟩ else 0
    let z (x : ℝ) (p : U) : ℕ → ℝ := Nat.rec x (fun n y => B (state p n) (hold p n,y,drv p n)+mark p n)
    let d (p : U) (n : ℕ) := ENNReal.ofReal (Real.exp (-(∑ k ∈ Finset.range n,S.q (state p k)*(hold p k:ℝ))))
    let Ξ (ω : Ω) : U :=
      (fun n => (S.state (n+1) ω,S.hold n ω),fun a => S.driver a ω,fun a => S.mark a.val ω)
    ∀ᵐ ω ∂S.Pmap i,
      (∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun u => π.L u ω)) =
        (∑' n,d (Ξ ω) n * L (state (Ξ ω) n) (hold (Ξ ω) n,z x (Ξ ω) n,drv (Ξ ω) n)) ∧
      (∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun u => π.R u ω)) =
        (∑' n,d (Ξ ω) n * R (state (Ξ ω) n) (hold (Ξ ω) n,z x (Ξ ω) n,drv (Ξ ω) n)) := by sorry
