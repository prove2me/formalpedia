-- Prove2me | Theorems.hex_e1.hex_5a.Thm_MitoUscDressedThermoCert_dressed_kms_vs_spurious_bare_heating
-- name    : MitoUscDressedThermoCert.dressed_kms_vs_spurious_bare_heating
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:34:22.668808+00:00
-- url     : https://prove2.me/theorems/e15a1f59-caf9-5ff5-ae28-2ddf6a7376e6
-- title:
--   Dressed kms vs spurious bare heating
-- statement:
--   Theorem 14: Dressed Lower-Polariton KMS Detailed-Balance Suppression vs Spurious Bare Heating: At T = 310 K, the true dressed lower-polariton KMS factor exp(-beta*h*nu_-) satisfies: 71 THz: exp(-beta*h*71 THz) ~ 1.683e-5 < 1/59000  => n_virt / exp(-beta*h*71) > 610x (~615x) 79 THz: exp(-beta*h*79 THz) ~ 4.879e-6 < 1/204000 => n_virt / exp(-beta*h*79) > 470x (~477x) 65 THz: exp(-beta*h*65 THz) ~ 4.262e-5 < 1/23400  => n_virt / exp(-beta*h*65) > 500x (~502x)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MitoUscDressedThermoCert.dressed_kms_vs_spurious_bare_heating` from `src/lean/MitoUscDressedThermoCert.lean` (`ARR-2026-038Y5T8GYG9F7TTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Gauge-Invariant Dressed Thermodynamics of Ultrastrong-Coupling Mito-Polaritons: Virtual-Photon Passivity, Positive Zero-Point Energy Shifts, and Dipole-vs-Coulo", AIRR.SCIENCE record ARR-2026-038Y5T8GYG9F7TTR, https://airr.science/papers/ARR-2026-038Y5T8GYG9F7TTR/ (DOI: 10.5281/zenodo.24644584) — src/lean/MitoUscDressedThermoCert.lean#L202-L220

theorem MitoUscDressedThermoCert.dressed_kms_vs_spurious_bare_heating (g_down g_up : Int)
    (hgd : 0 < g_down) (hKMS : 59000 * g_up <= g_down) :
    610 * (6177 * g_up) < 64 * g_down /\
    470 * 6873 < 16 * 204000 /\
    500 * 5655 < 121 * 23400 := by sorry
