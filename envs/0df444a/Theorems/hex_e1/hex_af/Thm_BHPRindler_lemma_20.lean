-- Prove2me | Theorems.hex_e1.hex_af.Thm_BHPRindler_lemma_20
-- name    : BHPRindler.lemma_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:54:42.60709+00:00
-- url     : https://prove2.me/theorems/e1af33f0-dd5d-52ed-b59f-d867a2e9dbe1
-- title:
--   Lemma 20 — $\sigma_C^{(2)}=\bar\sigma_A^{(1)}+I$
-- statement:
--   Let $d\ge2$ and $\beta\in\mathbb C^d$ a unit vector. With $\sigma_C^{(k)}=\operatorname{Tr}_A\sigma_{AC}^{(k)}$ and $\sigma_A^{(k)}=\operatorname{Tr}_C\sigma_{AC}^{(k)}$ for the terms $\sigma_{AC}^{(k)}$ of (74), $\sigma_C^{(2)}=\overline{\sigma_A^{(1)}}+I$ on the one-photon space (the bar is entrywise complex conjugation in the occupation basis).
--
--   Differences from the source:
--   - encoding: blocks indexed by k ≥ 1 (σ_A^{(k)}, σ_C^{(k)}) → Lean index k′ = k − 1 ≥ 0: sigmaA d β k′ = σ_A^{(k′+1)} on Sym^{k′+1}, sigmaC d β k′ = σ_C^{(k′+1)} on Sym^{k′}; reason: avoids natural-number subtraction k − 1; same family of statements
--   - encoding: input qudit Σ βᵢ a_i†|vac⟩ (normalized, standing assumption of Sec. 3.2) → unit vector β : Fin d → ℂ (DepolGaussian.IsUnitVec); reason: same inputs
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Lemma 20, p. 28

import Mathlib
import Definitions.hex_e7.hex_b3.Def_BHPRindler_SymRep

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ComplexConjugate

namespace BHPRindler

/-- **Lemma 20** (arXiv:1007.0997v3, p. 28). For `d ≥ 2` and a normalized input,
`σ_C^{(2)} = \overline{σ_A^{(1)}} + I` on the one-photon space, where `σ_C^{(k)} = Tr_A σ_{AC}^{(k)}` and
`σ_A^{(k)} = Tr_C σ_{AC}^{(k)}` (Lean: `sigmaC d β 1 = σ_C^{(2)}`, `sigmaA d β 0 = σ_A^{(1)}`;
the bar is entrywise complex conjugation in the occupation basis). -/
theorem lemma_20 (d : ℕ) (hd : 2 ≤ d) (β : Fin d → ℂ) (hβ : DepolGaussian.IsUnitVec β) :
    sigmaC d β 1 = (sigmaA d β 0).map star + 1 := by sorry

end BHPRindler
