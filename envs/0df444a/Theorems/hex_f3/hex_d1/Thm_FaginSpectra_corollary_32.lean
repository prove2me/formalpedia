-- Prove2me | Theorems.hex_f3.hex_d1.Thm_FaginSpectra_corollary_32
-- name    : FaginSpectra.corollary_32
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:55.247944+00:00
-- url     : https://prove2.me/theorems/f3d11e12-af6b-5e76-b4d3-e3e106a230a2
-- title:
--   Corollary 32: a spectrum $T$ in BIN with $\{n:2^n\in T\}$ not a spectrum
-- statement:
--   There is a spectrum $T$ in BIN such that $\{n:2^n\in T\}$ is not a spectrum.
--
--   Differences from the source:
--   - encoding: finite structures with a nonempty finite universe; spectrum {n : ⟨n⟩ ⊨ ∃Tσ} (pp. 47-49) → finite structures carried by types in Type (FinStr); S ∪ T for disjoint S, T is Mathlib's sum language; spectrumOf T σ evaluated on the universe Fin n; reason: satisfaction is invariant under isomorphism, so the classes are the same
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Corollary 32, p. 70 (PDF 29)

import Definitions.hex_5a.hex_98.Def_FaginSpectra_BIN

set_option autoImplicit false

namespace FaginSpectra

/-- Corollary 32 (p. 70, PDF 29). There is a spectrum `T` in `BIN` such that `{n : 2ⁿ ∈ T}` is not
a spectrum. -/
theorem corollary_32 :
    ∃ T ∈ BIN, ¬ IsSpectrum {n : ℕ+ | (2 : ℕ+) ^ (n : ℕ) ∈ T} := by sorry

end FaginSpectra
