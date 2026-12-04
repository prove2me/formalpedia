-- Prove2me | Theorems.hex_fe.hex_da.Thm_CatalanHashing_Dynamic_ps_tagged_arrival
-- name    : CatalanHashing.Dynamic.ps_tagged_arrival
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T17:55:25.885601+00:00
-- url     : https://prove2.me/theorems/feda706c-c841-538f-a297-6ab80251c370
-- title:
--   Tagged service and a uniform arrival in the reduced circular queue
-- statement:
--   In a processor-sharing queue with independent uniform circular arrivals, sample a uniform point of the tagged job’s service. The probability of seeing more than k other jobs is the probability that an independent uniform wall-time query sees more than k jobs in the system with the tagged job removed.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing, Appendix B, proof of Lemma B.5. https://arxiv.org/html/2611.05235v1#A2

import Definitions.hex_98.hex_6f.Def_CatalanHashing_Dynamic_ServicePopulation
import Definitions.hex_03.hex_f6.Def_CatalanHashing_Dynamic_ProcessorSharingLine
import Definitions.hex_3f.hex_38.Def_CatalanHashing_Dynamic_PSService

open MeasureTheory
open scoped ENNReal Classical

namespace CatalanHashing.Dynamic

theorem ps_tagged_arrival (m : ℕ) [NeZero m] {ι : Type*} [Fintype ι]
    (len : ι → ℕ) (pos : ∀ i, 1 ≤ len i) (room : (∑ i, len i) < m) (x : ι) (k : ℕ) :
    let J := {i : ι // i ≠ x}
    let L : J → ℕ := fun i => len i.1
    FairSojourn.meanServiceTail m len x (k+1) =
    ∫⁻ h : J → unitInterval, (let cut := FairSojourn.lapStart m L (fun i => canonical m (h i))
      let a := fun i => FairSojourn.arrival cut (h i)
      let d := ProcessorSharingLine.lineDepartures (fun i => (L i : ℝ)) a
      ∫⁻ u : unitInterval, if k < (PSService.active a d ((u : ℝ) * m)).card then (1 : ℝ≥0∞) else 0) ∂(Measure.pi fun _ => volume) := by sorry

end CatalanHashing.Dynamic
