-- Prove2me | Theorems.hex_de.hex_82.Thm_XYSort_RAM_Request_gather_run
-- name    : XYSort.RAM.Request.gather_run
-- status  : Proved
-- author  : @orz
-- created : 2026-12-16T09:47:56.236566+00:00
-- url     : https://prove2.me/theorems/de8259fa-64a4-507c-a73a-35dfaf79f57c
-- title:
--   Preparing the sampled block systems for $X+Y$ on the word RAM
-- statement:
--   Start with an admissible recovered forest, selected pivots and positive comparison gaps in nondecreasing order. Fix the arithmetic scheme and its word and workspace bounds. For each admissible instance of size $n$ there is a set $E$ of independent block-sampling tapes such that
--
--   $$
--   \Pr[E]\le 2n^{-8}.
--   $$
--
--   For every tape outside $E$ and every matching recovered input state, the gathering program produces the partition, column order and sampled systems with their reconstruction and error guarantees. It takes at most a fixed multiple of $n^2$ steps.
--
--   The exceptional set is chosen before any of the block solutions are known.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 9–13, Sections 5.1–5.5. The statement records an intermediate step of the formal proof.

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
set_option maxHeartbeats 500000 in
theorem gather_run (U : Program) (X Y : Fin n → ℝ) (ph : Phase S H n U)
    (hm : M≤sampleLength n) (pert : Perturbation X Y queryArity ε)
    (mono : Monotone (gap P Q (signedInputs X Y ε))) (pos : ∀ i, 0<gap P Q (signedInputs X Y ε) i)
    (useful : Useful tag P Q T) (heavy : HeavyOK tag P Q (lightR n) D)
    (some : ∃ s, Recovered U s B D T hp G J α) :
    ∃ bad : Finset (BlockDraw.Coins U n),
      (bad.card:ℝ)/Fintype.card (BlockDraw.Coins U n) ≤ 2/(n:ℝ)^8 ∧
      ∀ w ∉ bad, ∀ s, Recovered U s B D T hp G J α → BlockDraw.Seed w s →
        ∀ (tape : ℕ → Fin (radix U n)),
        ∃ t≤gatherFactor S H*n^2, ∃ z, Exec U X Y tape (gather S H) s t z ∧
          Gathered S H s z tag P Q D T hp G J α (gap P Q (signedInputs X Y ε)) := by sorry
end
end XYSort.RAM.Request
