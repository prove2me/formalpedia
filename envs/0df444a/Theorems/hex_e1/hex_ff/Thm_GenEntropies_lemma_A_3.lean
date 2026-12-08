-- Prove2me | Theorems.hex_e1.hex_ff.Thm_GenEntropies_lemma_A_3
-- name    : GenEntropies.lemma_A_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:21.233322+00:00
-- url     : https://prove2.me/theorems/e1ff27bc-34aa-5994-991c-82e6f27da63b
-- title:
--   Lemma A.3: $P(\rho,\Pi\rho\Pi)\le\frac1{\sqrt{\mathrm{Tr}\rho}}\sqrt{(\mathrm{Tr}\rho)^2-(\mathrm{Tr}\Pi^2\rho)^2}$ for $0\le\Pi\le1$
-- statement:
--   For $\rho\in\mathcal S_\le(\mathcal H)$ and every operator $0\le\Pi\le1$: $P(\rho,\Pi\rho\Pi)\le\frac1{\sqrt{\operatorname{Tr}\rho}}\sqrt{(\operatorname{Tr}\rho)^2-(\operatorname{Tr}\Pi^2\rho)^2}$.
--
--   Differences from the source:
--   - reading: P(ρ, ΠρΠ) for the purified distance of subnormalized states (p. 5) → purifiedDist defined by the same formula for every PSD pair of trace ≤ 1, so ΠρΠ of trace 0 is covered; reason: ΠρΠ can have trace 0 (outside S≤); the generalized fidelity formula is well defined there and the proof (102) uses it
-- source:
--   Dupuis, Krämer, Faist, Renes, Renner, Generalized Entropies, arXiv:1211.3141v2, Lemma A.3, p. 16

import Mathlib
import Definitions.hex_61.hex_10.Def_GenEntropies_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MatrixMap Filter Topology

namespace GenEntropies

/-- Lemma A.3, arXiv:1211.3141v2, p. 16, Eq. (101). For `ρ ∈ S≤(H)` and `0 ≤ Π ≤ 1`:
`P(ρ, ΠρΠ) ≤ (1/√Tr ρ) √((Tr ρ)² − (Tr Π²ρ)²)`. -/
theorem lemma_A_3 {d : Type*} [Fintype d] [DecidableEq d] (ρ P : Matrix d d ℂ)
    (hρ : IsSubState ρ) (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef) :
    purifiedDist ρ (P * ρ * P) ≤
      1 / Real.sqrt ρ.trace.re *
        Real.sqrt (ρ.trace.re ^ 2 - ((P * P * ρ).trace.re) ^ 2) := by sorry

end GenEntropies
