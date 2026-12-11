-- Prove2me | Theorems.hex_e2.hex_5b.Thm_DualChowExtensions_coloop_paving_sw_monotonicity_all_j
-- name    : DualChowExtensions.coloop_paving_sw_monotonicity_all_j
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:09:26.533177+00:00
-- url     : https://prove2.me/theorems/e25b03b5-aecf-50a6-a297-c725a1746ee2
-- title:
--   Coloop paving sw monotonicity all j: **Theorem 2C (Unconditional All-j S/W Monotonicity for ALL Paving Matroids):**
-- statement:
--   **Theorem 2C (Unconditional All-j S/W Monotonicity for ALL Paving Matroids):**
--       For EVERY `j : Nat` and EVERY pair of integer sequences `Φ, φ : Nat → Int` with
--       `0 < Φ j`, `0 ≤ φ k ≤ Φ k`, `0 ≤ Φ (j+1) ≤ Φ j`, and ratio monotonicity
--       `Φ k * φ j ≤ φ k * Φ j` (`k < j`) and `Φ j * φ (j+1) ≤ φ j * Φ (j+1)`,
--       we have `s_j * w_{j+1} ≤ s_{j+1} * w_j`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DualChowExtensions.coloop_paving_sw_monotonicity_all_j` from `lean/DualChowExtensionsSharp.lean` (`ARR-2026-4QBJPPCHQF915APP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 &", AIRR.SCIENCE record ARR-2026-4QBJPPCHQF915APP, https://airr.science/papers/ARR-2026-4QBJPPCHQF915APP/ (DOI: 10.5281/zenodo.24731803) — lean/DualChowExtensionsSharp.lean#L140-L231

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem DualChowExtensions.coloop_paving_sw_monotonicity_all_j
    (Φ φ : Nat → Int) (j : Nat)
    (hΦj_pos : 0 < Φ j)
    (hΦjp_nn : 0 ≤ Φ (j + 1))
    (hdec : Φ (j + 1) ≤ Φ j)
    (hge : ∀ k, k ≤ j → 0 ≤ φ k ∧ φ k ≤ Φ k)
    (hmono_k : ∀ k, k < j → Φ k * φ j ≤ φ k * Φ j)
    (hmono_j : Φ j * φ (j + 1) ≤ φ j * Φ (j + 1)) :
    let Pj := sumPrefix φ j
    let Sj := sumPrefix (fun k => Φ k - φ k) j
    let wj := Φ j + Pj
    let wjp := Φ (j + 1) + (Pj + φ j)
    let sj := Sj + (Φ j - φ j)
    let sjp := sj + (Φ (j + 1) - φ (j + 1))
    sj * wjp ≤ sjp * wj := by sorry
