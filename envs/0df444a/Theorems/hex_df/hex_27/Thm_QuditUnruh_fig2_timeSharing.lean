-- Prove2me | Theorems.hex_df.hex_27.Thm_QuditUnruh_fig2_timeSharing
-- name    : QuditUnruh.fig2_timeSharing
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:17.507507+00:00
-- url     : https://prove2.me/theorems/df2700aa-bcb1-5dc2-a557-880c454a18aa
-- title:
--   Fig. 2 claim — the CQ and CE regions of the qudit Unruh channel strictly beat time-sharing (corrected: $z=0$ excluded)
-- statement:
--   For $d\in\{2,5\}$ and $z\in\{1/4,1/2,3/4\}$, the CQ and CE capacity regions of the qudit Unruh channel $\mathcal N_{d,z}$ strictly contain their time-sharing regions (as in Figure 1).
--
--   Differences from the source:
--   - correction: the caption lists z = 0, 0.25, 0.5, 0.75 → z ∈ {1/4, 1/2, 3/4}; reason: N_{d,0} is the noiseless qudit channel (only the k = 1 block, Cl_{1→1} = id), whose regions coincide with their time-sharing regions, so "larger" fails at z = 0
--   - reading: "larger than that of the time-sharing protocols" → strict containment T ⊂ C, with the time-sharing regions of Figure 1; reason: as in the Fig. 1 claim
--   - encoding: the qudit Unruh channel of Definition 1 (two-mode squeezers (2) with acceleration r), acting on single-excitation inputs → the channel of the explicit isometry (3) (unruhV d z) from ℂ^d into the tensor product of Bob's and Eve's d-mode Fock spaces, basis Fin d → ℕ, with z = tanh² r ∈ [0,1); reason: Eq. (3) is the paper's own formula for the squeezers on single-excitation inputs (quoted from [3]); 1/cosh^{d+1} r = (1−z)^{(d+1)/2} and tanh^{k−1} r = z^{(k−1)/2}; r ≥ 0 ↔ z ∈ [0,1); same channel
--   - encoding: logarithm of unspecified base (base d in the figures) → natural logarithm (Real.log, Real.negMulLog with 0 log 0 = 0); reason: every region and point is linear in the entropies, so a change of base rescales both sides of each identity by the same factor
-- source:
--   Jochym-O'Connor, Brádler, Wilde, Trade-off coding for universal qudit cloners motivated by the Unruh effect, arXiv:1103.0286v2, Fig. 2 claim: Unruh trade-off coding beats time-sharing (p. 16), p. 16

import Mathlib
import Definitions.hex_e0.hex_00.Def_QuditUnruh_Channel
import Definitions.hex_cc.hex_fa.Def_QuditUnruh_UnruhCloner
import Definitions.hex_12.hex_9e.Def_QuditUnruh_Regions
import Definitions.hex_5a.hex_87.Def_QuditUnruh_Tradeoff

/-!
Jochym-O'Connor, Brádler, Wilde, arXiv:1103.0286v2, Figure 2 and p. 16:
"Plots of the (a) CQ and (b) CE capacity regions for the qudit Unruh channel, for dimensions
d = 2, 5, with acceleration parameter z = 0, 0.25, 0.5, 0.75. The logarithms taken in the
calculation of the entropic quantities are in base d. Both the classically-enhanced quantum
region and the entanglement-assisted classical region are larger than that of the time-sharing
protocols". Text (p. 16): "The figure shows that both classically-enhanced quantum coding and
entanglement-assisted classical coding beat a time-sharing protocol."

Correction (boundary): `N_{d,0}` is the noiseless qudit channel (only the `k = 1` block), whose
regions coincide with their time-sharing regions, so `z = 0` is excluded. "Larger" is strict
containment; the time-sharing regions are those of Figure 1 (p. 14).
-/

namespace QuditUnruh

/-- **Figure 2 claim** (corrected: `z = 0` excluded). For `d ∈ {2, 5}` and
`z ∈ {1/4, 1/2, 3/4}`, the CQ and CE capacity regions of the qudit Unruh channel strictly
contain their time-sharing regions. -/
theorem fig2_timeSharing (d : ℕ) (z : ℝ) (hd : d = 2 ∨ d = 5)
    (hz : z = 1 / 4 ∨ z = 1 / 2 ∨ z = 3 / 4) :
    timeShareCQ (capCQ (unruhV d z)) ⊂ capCQ (unruhV d z) ∧
    timeShareCE d (capCE (unruhV d z)) ⊂ capCE (unruhV d z) := by sorry

end QuditUnruh
