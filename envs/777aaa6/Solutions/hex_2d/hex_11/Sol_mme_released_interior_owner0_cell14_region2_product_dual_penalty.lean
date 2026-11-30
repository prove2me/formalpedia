-- Prove2me | solution 1 for mme_released_interior_owner0_cell14_region2_product_dual_penalty
-- status  : ACCEPTED   (prove)
-- author  : @Robertboy18
-- created : 2026-09-23T12:25:14.54299+00:00
-- url     : https://prove2.me/submissions/156589a5-03b4-475e-9ae6-5c177d31eb34

import Theorems.hex_4a.hex_50.Thm_mme_rational_product_dual_penalty_certificate
import Theorems.hex_b4.hex_83.Thm_mme_rational_log_series_certificate
import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles

open scoped BigOperators
open MME.RegionRate MME.ReleasedInterior

private def alphaQ (c : MME.ReleasedInterior.Split 14) : ℚ :=
  (splitWeight 0 14 2 c : ℚ) / 1000000000000

private def weights : Fin 3 → Fin 5 → ℚ :=
  ![![(29897812654150000000000000000000000 / 380130063584259277376354941914378093), (29897800737850000000000000000000000 / 380130063584259277376354941914378093), (1 / 1), (1 / 1), (1 / 1)], ![(1 / 1), (38988518899 / 250000000000), (3834178582173 / 1000000000000), (3834175156773 / 1000000000000), (155953712687 / 1000000000000)], ![(291611803547 / 500000000000), (105107795429 / 100000000000), (18225723881 / 31250000000), (1 / 1), (1 / 1)]]

private def weightScale : Fin 3 → Fin 5 → ℤ :=
  ![![4, 4, 0, 0, 0], ![0, 3, -1, -1, 3], ![1, 0, 1, 0, 0]]

private def weightLower : Fin 3 → Fin 5 → ℚ :=
  ![![(-317841018051 / 125000000000), (-9932533371 / 3906250000), (0 / 1), (0 / 1), (0 / 1)], ![(0 / 1), (-1858193702279 / 1000000000000), (1343955222091 / 1000000000000), (268790865741 / 200000000000), (-929098014653 / 500000000000)], ![(-539184620551 / 1000000000000), (9963252137 / 200000000000), (-107837075991 / 200000000000), (0 / 1), (0 / 1)]]

private def weightUpper : Fin 3 → Fin 5 → ℚ :=
  ![![(-2542728144407 / 1000000000000), (-101709141719 / 40000000000), (0 / 1), (0 / 1), (0 / 1)], ![(0 / 1), (-929096851139 / 500000000000), (335988805523 / 250000000000), (671977164353 / 500000000000), (-371639205861 / 200000000000)], ![(-10783692411 / 20000000000), (24908130343 / 500000000000), (-269592689977 / 500000000000), (0 / 1), (0 / 1)]]

private def alphaScale (c : MME.ReleasedInterior.Split 14) : ℤ :=
  ([3, 2, 8, 8, 2, 3] : List ℤ).getD
    ((seed 0 14).splits.idxOf (sourceShape 0 c)) 0

private def alphaLower (c : MME.ReleasedInterior.Split 14) : ℚ :=
  ([(-434489575567 / 250000000000), (-1148957555017 / 1000000000000), (-4940108794319 / 1000000000000), (-2470053812647 / 500000000000), (-287239265049 / 250000000000), (-868979417411 / 500000000000)] : List ℚ).getD
    ((seed 0 14).splits.idxOf (sourceShape 0 c)) 0

private def alphaUpper (c : MME.ReleasedInterior.Split 14) : ℚ :=
  ([(-1737958302267 / 1000000000000), (-143619694377 / 125000000000), (-2470054397159 / 500000000000), (-4940107625293 / 1000000000000), (-229791412039 / 200000000000), (-1737958834821 / 1000000000000)] : List ℚ).getD
    ((seed 0 14).splits.idxOf (sourceShape 0 c)) 0

private theorem weights_pos : ∀ i j, 0 < weights i j := by decide +kernel

private theorem alpha_pos : ∀ c, 0 < alphaQ c := by decide +kernel

private theorem weight_logs (i : Fin 3) (j : Fin 5) :
    (weightLower i j : ℝ) ≤ Real.log (weights i j : ℝ) ∧
      Real.log (weights i j : ℝ) ≤ (weightUpper i j : ℝ) := by
  apply mme_rational_log_series_certificate (weights i j) (weights_pos i j)
    (weightScale i j) 16 (weightLower i j) (weightUpper i j)
  all_goals revert i j; decide +kernel

private theorem alpha_logs (c : MME.ReleasedInterior.Split 14) :
    (alphaLower c : ℝ) ≤ Real.log (alphaQ c : ℝ) ∧
      Real.log (alphaQ c : ℝ) ≤ (alphaUpper c : ℝ) := by
  apply mme_rational_log_series_certificate (alphaQ c) (alpha_pos c)
    (alphaScale c) 16 (alphaLower c) (alphaUpper c)
  all_goals revert c; decide +kernel

/-- A rational product dual bounds the natural-log entropy penalty of the
actual released interior split distribution. -/
theorem solution :
    Real.log 2 * MME.RecursiveThinSplit.entropyPenalty
      (fun c : MME.ReleasedInterior.Split 14 =>
        (splitWeight 0 14 2 c : ℝ) / 1000000000000) ≤
          (1 / 1000000000 : ℝ) := by
  have hprob : ∑ c, alphaQ c = 1 := by decide +kernel
  have hmass : ∑ c : MME.ReleasedInterior.Split 14, ∏ i, weights i (c.val i) ≤ 1 := by
    decide +kernel
  have h := mme_rational_product_dual_penalty_certificate alphaQ
    (fun c => (alpha_pos c).le) hprob weights weights_pos hmass weightLower alphaUpper
    (fun i j => (weight_logs i j).1) (fun c _ => (alpha_logs c).2)
    (1 / 1000000000)
  have hbound : Real.log 2 * MME.RecursiveThinSplit.entropyPenalty
      (fun c => (alphaQ c : ℝ)) ≤ ((1 / 1000000000 : ℚ) : ℝ) := by
    apply h
    decide +kernel
  simpa only [alphaQ, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat,
    Rat.cast_one, Rat.cast_zero] using hbound


#print axioms solution
