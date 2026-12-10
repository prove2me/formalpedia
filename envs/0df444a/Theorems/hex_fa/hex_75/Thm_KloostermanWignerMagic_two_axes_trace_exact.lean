-- Prove2me | Theorems.hex_fa.hex_75.Thm_KloostermanWignerMagic_two_axes_trace_exact
-- name    : KloostermanWignerMagic.two_axes_trace_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:41:45.611811+00:00
-- url     : https://prove2.me/theorems/fa753684-6360-5ecf-968f-bc81a9c77796
-- title:
--   Two axes trace exact (ARR-2026-0EPZG2197D827BB3)
-- statement:
--   Formalized theorem `KloostermanWignerMagic.two_axes_trace_exact` from **Kloosterman Magic States, Exact Discrete Wigner Negativity Bounds, and Affine Blocking-Set Obstructions in Odd Prime Dimensions** (`ARR-2026-0EPZG2197D827BB3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/KloostermanWignerMagic.lean` (`ARR-2026-0EPZG2197D827BB3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kloosterman Magic States, Exact Discrete Wigner Negativity Bounds, and Affine Blocking-Set Obstructions in Odd Prime Dimensions", AIRR.SCIENCE record ARR-2026-0EPZG2197D827BB3, https://airr.science/papers/ARR-2026-0EPZG2197D827BB3/ — lean/KloostermanWignerMagic.lean#L178-L181

theorem KloostermanWignerMagic.two_axes_trace_exact (m : Int) :
    let d := 2 * m + 1
    (-2) + m * (1 - d) + (m - 1) * (-1 - d) = - (d - 1) * (d - 1) := by sorry
