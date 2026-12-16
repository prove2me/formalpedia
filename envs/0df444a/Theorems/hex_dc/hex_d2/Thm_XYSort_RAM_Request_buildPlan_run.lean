-- Prove2me | Theorems.hex_dc.hex_d2.Thm_XYSort_RAM_Request_buildPlan_run
-- name    : XYSort.RAM.Request.buildPlan_run
-- status  : Proved
-- author  : @orz
-- created : 2026-12-16T09:57:45.657638+00:00
-- url     : https://prove2.me/theorems/dcd263db-7028-53ab-99ff-8620ceac4eee
-- title:
--   Constructing the change of variables for ordered gaps
-- statement:
--   For a recovered comparison forest with positive nondecreasing perturbed gaps, fix the bin layout of the selected gaps and pivots. Assume the prescribed arithmetic and sample-size bounds. There is a uniform word program that constructs the corresponding plan in memory. For each fixed arithmetic scheme and precision base its execution time satisfies
--
--   $$
--   T\le C n^2.
--   $$
--
--   The plan supplies the change of variables, representative choices and weights used to partition the constraints before sampling individual blocks.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 9–12, Sections 5.1–5.4. The statement records an intermediate step of the formal proof.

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
set_option maxHeartbeats 2000000 in
theorem buildPlan_run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
    (ph : Phase S H n U) (hm : M≤sampleLength n)
    (pert : Perturbation X Y queryArity ε)
    (mono : Monotone (gap P Q (signedInputs X Y ε))) (pos : ∀ i, 0<gap P Q (signedInputs X Y ε) i)
    (old : Recovered U s B D T hp G J α)
    (L : Bins.Layout (Bins.enumTimes (G∪J)) (gap P Q (signedInputs X Y ε))) :
    ∃ t≤setupTimeFactor S H*n^2, ∃ z, Exec U X Y tape (buildPlan S H) s t z ∧
      Planned S H s z tag P Q D T hp G J α L := by sorry
end
end XYSort.RAM.Request
