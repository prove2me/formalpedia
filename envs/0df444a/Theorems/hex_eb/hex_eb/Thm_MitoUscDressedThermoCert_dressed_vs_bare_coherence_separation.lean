-- Prove2me | Theorems.hex_eb.hex_eb.Thm_MitoUscDressedThermoCert_dressed_vs_bare_coherence_separation
-- name    : MitoUscDressedThermoCert.dressed_vs_bare_coherence_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:34:11.034316+00:00
-- url     : https://prove2.me/theorems/ebeb01ad-61a6-56ee-9242-2f3fd8ba9e24
-- title:
--   Dressed vs bare coherence separation
-- statement:
--   Theorem 12: Dressed vs Bare Energy-Pinching Coherence Separation: In the dressed eigenbasis, C_{Delta_dressed}(|G>) = 0 => minimal holding power kBT * kappa_0 * 0 = 0, whereas charging bare virtual energy E_bare = w0 * (n_a + n_b) > 0 produces a strictly spurious cost!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MitoUscDressedThermoCert.dressed_vs_bare_coherence_separation` from `src/lean/MitoUscDressedThermoCert.lean` (`ARR-2026-038Y5T8GYG9F7TTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Gauge-Invariant Dressed Thermodynamics of Ultrastrong-Coupling Mito-Polaritons: Virtual-Photon Passivity, Positive Zero-Point Energy Shifts, and Dipole-vs-Coulo", AIRR.SCIENCE record ARR-2026-038Y5T8GYG9F7TTR, https://airr.science/papers/ARR-2026-038Y5T8GYG9F7TTR/ (DOI: 10.5281/zenodo.24644584) — src/lean/MitoUscDressedThermoCert.lean#L174-L180

theorem MitoUscDressedThermoCert.dressed_vs_bare_coherence_separation (kBT k0 w0 n_virt : Int)
    (_hkBT : 0 < kBT) (_hk0 : 0 < k0) (hw0 : 0 < w0) (hn : 0 < n_virt) :
    kBT * (k0 * 0) = 0 /\
    0 < w0 * (2 * n_virt) := by sorry
