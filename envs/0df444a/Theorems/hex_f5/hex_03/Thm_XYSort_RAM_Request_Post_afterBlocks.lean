-- Prove2me | Theorems.hex_f5.hex_03.Thm_XYSort_RAM_Request_Post_afterBlocks
-- name    : XYSort.RAM.Request.Post.afterBlocks
-- status  : Proved
-- author  : @orz
-- created : 2026-12-16T09:52:06.838393+00:00
-- url     : https://prove2.me/theorems/f5035eda-b9fe-5bcf-baf4-eeeef167c0b7
-- title:
--   Recovering the packed integer model from the stored block solutions
-- statement:
--   Assume the stored signed vectors solve the sampled blocks with the prescribed error tolerance. Suppose their widths and memory layout satisfy the stated bounds and that the low memory holding the change of coordinates is preserved. A deterministic reconstruction program writes two nonnegative integer lists with distinct indexed sums, bounded bit length and at most the allowed comparison loss. Its instruction count satisfies
--
--   $$
--   T\le 5200020000000\, n^2.
--   $$
--
--   The original sample remains accessible. The result is in the packed format used by the prefix index.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 12–15, Sections 5.5–5.6 and 6.1. The statement records an intermediate step of the formal proof.

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces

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
local notation "f₀" => (G∪J)
local notation "dbl₀" => (Dual.fullMap tag P Q D T hp (Bins.enumTimes f₀))
local notation "view₀" => (GCols.model (α:=α) (w:=formWeights tag P Q D T hp J)
  (rep:=reps n L) (r:=chosenPeriod n L (formWeights tag P Q D T hp J) F₀)
  n L C₀ rowsPart e y tag P Q dbl₀)
local notation "wid₀" => (fullWidth S H n q₀ J.card)
local notation "live₀" => (fun i => AllBlocks.active A₀ n (rowsPart.id i))
local notation "ker₀" => (PCols.kernel g₀ J)
local notation "den₀" => (PCols.den g₀ J)
variable {h : Sampled S H s v tag P Q D T hp G J α L rowsPart e y}
set_option maxHeartbeats 2800000 in
theorem Post.afterBlocks (p : Post h z) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (ph : Supported S H n U) (big : Restore.Large H n) (fac : Fast.factor H≤U.factor+1)
    (hm : M≤n^2) {out : Data} {x : (D₀).Assignment} {w : Fin l → ℕ}
    (low : AllBlocks.Low n z out)
    (fin : AllBlocks.Final n q₀ J.card (f₀).card wid₀ (A₀).N out)
    (tab : AllBlocks.Table n D₀ rowsPart.id out x w)
    (meet : (D₀).meets n x y) :
    ∃ t≤5200020000000*n^2, ∃ res, Exec U X Y tape (Restore.complete H) out t res ∧
      Delivered P Q z res := by sorry
end
end XYSort.RAM.Request
