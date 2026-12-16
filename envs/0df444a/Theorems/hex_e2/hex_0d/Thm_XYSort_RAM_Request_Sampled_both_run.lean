-- Prove2me | Theorems.hex_e2.hex_0d.Thm_XYSort_RAM_Request_Sampled_both_run
-- name    : XYSort.RAM.Request.Sampled.both_run
-- status  : Proved
-- author  : @orz
-- created : 2026-12-16T09:47:36.278047+00:00
-- url     : https://prove2.me/theorems/e20d8174-3291-52be-805d-0e50ecc3ec69
-- title:
--   Materializing pivot and gap columns of the sampled systems
-- statement:
--   Fix valid sampled block data and the associated recovered comparison forest. Assume $M\le n^2$ rows and the word and dimension bounds of the arithmetic scheme. A single command constructs both the stored pivot information and the sampled gap-column data, with labels and offsets in the same block order. Its running time satisfies
--
--   $$
--   T\le C n^2,
--   $$
--
--   where $C$ depends only on the fixed scheme and interpolation base. The resulting memory gives the two components from which the trial solver can request matrix entries at a chosen precision.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 9–13, Sections 5.2–5.5. The statement records an intermediate step of the formal proof.

import Definitions.hex_3e.hex_05.Def_XYSortCore

namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
local notation "g₀" => (matrixRows tag P Q D T hp)
local notation "q₀" => (Finset.card (sources D T))
set_option quotPrecheck false in
local notation "r₀" => (fun j : J => Fin.val (Cut.Columns.pidx (show J⊆G∪J from subset_union_right) j))
local notation "m₀" => (PCols.model n A₀ C₀ rowsPart e y r₀)
local notation "a₀" => (arena S H n q₀ J.card)
local notation "f₀" => (G∪J)
local notation "dbl₀" => (Dual.fullMap tag P Q D T hp (Bins.enumTimes f₀))
local notation "view₀" => (GCols.model (α:=α) (w:=formWeights tag P Q D T hp J)
  (rep:=reps n L) (r:=chosenPeriod n L (formWeights tag P Q D T hp J) F₀)
  n L C₀ rowsPart e y tag P Q dbl₀)
local notation "wid₀" => (fullWidth S H n q₀ J.card)
set_option maxHeartbeats 3200000 in
theorem Sampled.both_run (h : Sampled S H s v tag P Q D T hp G J α L rowsPart e y)
    (old : Recovered U s B D T hp G J α) (ph : Supported S H n U)
    (hm : M≤n^2) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) :
    ∃ t≤bothFactor S H*n^2, ∃ z, Exec U X Y tape (both S H) v t z ∧ Panel h z := by sorry
end
end XYSort.RAM.Request
