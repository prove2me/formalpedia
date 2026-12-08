-- Prove2me | Theorems.hex_fe.hex_a2.Thm_FiniteEnergyPlane_diskJet2_add_smul
-- name    : FiniteEnergyPlane.diskJet2_add_smul
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T17:59:23.566711+00:00
-- url     : https://prove2.me/theorems/fea221ab-9541-595d-8a19-36f17770cc8c
-- title:
--   The L^4 2-jet is linear on maps smooth on the closed disk
-- statement:
--   For maps $f,g:\mathbb C\to V_1=\mathbb R^4$ smooth on the closed unit disk and real numbers $a,b$, the $L^4$ 2-jet satisfies
--   $$\mathrm{jet}_2(af+bg)=a\,\mathrm{jet}_2 f+b\,\mathrm{jet}_2 g,$$
--   where $\mathrm{jet}_2 v=(v,Dv,D^2v)$ is taken as a triple of $L^4$ classes on the open unit disk (`diskJet2`).
--
--   Role: makes the 2-jets of smooth tangent sections a linear subspace of the jet space, so that `diskW2p` is the closure of that set itself (Hofer's local disk family, Thm 17).
--
--   Formalization note: `diskJet2` sends a map that is not in $L^4$ to $0$ componentwise; smoothness on the closed disk rules this case out.
-- source:
--   Standard; cf. H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), Section 4

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- The `L⁴` 2-jet is linear on maps smooth on the closed unit disk. -/
theorem diskJet2_add_smul (f g : ℂ → V 1) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1))
    (hg : ContDiffOn ℝ ∞ g (closedBall 0 1)) (a b : ℝ) :
    diskJet2 (a • f + b • g) = a • diskJet2 f + b • diskJet2 g := by
  sorry

end FiniteEnergyPlane
