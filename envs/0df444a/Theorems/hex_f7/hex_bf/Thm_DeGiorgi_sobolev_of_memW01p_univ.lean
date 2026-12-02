-- Prove2me | Theorems.hex_f7.hex_bf.Thm_DeGiorgi_sobolev_of_memW01p_univ
-- name    : DeGiorgi.sobolev_of_memW01p_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:43:34.761327+00:00
-- url     : https://prove2.me/theorems/f7bf454a-7d06-5e05-b780-4adbb1a12b60
-- title:
--   De Giorgi: sobolev of mem W01p univ
-- statement:
--   Whole-space Sobolev inequality specialized to the `MemW₀^{1,p}` data
--   already stored in the `MemW₀^{1,p}` witness predicate.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Approximation.lean#L1510-L1539
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Approximation.lean#L1510-L1539

import Definitions.hex_e0.hex_bd.Def_DeGiorgi_SobolevSpace_Witnesses
import Definitions.hex_be.hex_8a.Def_DeGiorgi_SobolevSpace_Approximation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.sobolev_of_memW01p_univ
    {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ))
    {u : E → ℝ}
    (hu : MemW01p (ENNReal.ofReal p) u Set.univ volume) :
    ∃ hw : MemW1pWitness (ENNReal.ofReal p) u Set.univ volume,
      eLpNorm u (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) volume ≤
        ENNReal.ofReal (C_gns d p) *
          eLpNorm (fun x => ‖hw.weakGrad x‖) (ENNReal.ofReal p) volume := by sorry
