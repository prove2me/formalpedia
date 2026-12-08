-- Prove2me | Theorems.hex_ed.hex_9f.Thm_FaginSpectra_theorem_18
-- name    : FaginSpectra.theorem_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:24.373762+00:00
-- url     : https://prove2.me/theorems/ed9fa650-3250-55e0-9a43-3e64b31588ec
-- title:
--   Theorem 18: generalized spectra are closed under complement iff non-Hamiltonian directed graphs form a $\{Q\}$-spectrum
-- statement:
--   Let $\mathrm A=\{\mathfrak A\in\mathrm{Fin}(Q):\mathfrak A\text{ has a Hamilton cycle}\}$, $Q$ a binary predicate symbol. The class of generalized spectra is closed under complement iff $\mathrm{Fin}(Q)\setminus\mathrm A$ is a $\{Q\}$-spectrum.
--
--   Differences from the source:
--   - encoding: finite structures with a nonempty finite universe; spectrum {n : ⟨n⟩ ⊨ ∃Tσ} (pp. 47-49) → finite structures carried by types in Type (FinStr); S ∪ T for disjoint S, T is Mathlib's sum language; spectrumOf T σ evaluated on the universe Fin n; reason: satisfaction is invariant under isomorphism, so the classes are the same
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Theorem 18, p. 63 (PDF 22)

import Definitions.hex_ad.hex_45.Def_FaginSpectra_Hamilton

set_option autoImplicit false

namespace FaginSpectra

/-- Theorem 18 (p. 63, PDF 22). Let `A = {𝔄 ∈ Fin(Q) : 𝔄 has a Hamilton cycle}`. The class of
generalized spectra is closed under complement iff the complement of the `{Q}`-spectrum `A` is a
`{Q}`-spectrum. -/
theorem theorem_18 : GenSpecClosedCompl ↔ IsSSpectrum hamClassᶜ := by sorry

end FaginSpectra
