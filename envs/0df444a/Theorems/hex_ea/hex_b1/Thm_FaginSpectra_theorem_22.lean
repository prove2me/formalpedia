-- Prove2me | Theorems.hex_ea.hex_b1.Thm_FaginSpectra_theorem_22
-- name    : FaginSpectra.theorem_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:41.988081+00:00
-- url     : https://prove2.me/theorems/eab14ccb-9ffb-5184-866c-7ac8c193d640
-- title:
--   Theorem 22 (corrected: Π, Π₁ boundary conventions in the pairing): spectra are closed under complement iff $\mathbb Z^+\setminus\mathrm{UNIV}_1$ is a spectrum
-- statement:
--   For every standard pairing $t$, the class of spectra is closed under complement iff the complement of the spectrum $\mathrm{UNIV}_1$ is a spectrum.
--
--   Differences from the source:
--   - correction: Π: functions computable by a one-tape deterministic Turing machine in polynomial time (l ↦ l^k) → polynomial time l ↦ (l + 2)^k; reason: boundary convention: with l^k the value at the empty word is computed in 0 steps, which forces f(Λ) = Λ; then Σ* (in NP through a machine with q₀ = q_A) has no ∝-reduction to a set of binary numerals or to REAL, and Theorems 21(1) and 36 fail as printed; the bound (l + 1)^k still allows one step at Λ (len f(Λ) ≤ 1), and no one-digit numeral is in UNIV and no word of length ≤ 1 is in REAL, so the bound is (l + 2)^k, which allows any fixed value at Λ; (l + 2)^k ≤ l^{2k} for l ≥ 2, so Π agrees with the printed class on inputs of length ≥ 2 up to the choice of k (DISPROOF.md)
--   - correction: Π₁: computable by a one-tape deterministic Turing machine in exponential time (l ↦ 2^{kl}), with len(f(w)) ≤ c · len(w) for each w in the domain of f → time l ↦ 2^{k(l+1)}, with len(f(w)) ≤ c · (len(w) + 1); reason: boundary convention: the printed length bound forces f(Λ) = Λ, so Σ* ∈ NP₁ has no ∝₁-reduction to a set of binary numerals and Theorem 21(2) and Corollary 23 fail as printed; the printed time 2^{k·0} = 1 step at Λ still forces len f(Λ) ≤ 1, and no one-digit numeral is in UNIV₁, so the time bound is also repaired; for nonempty w both repaired bounds are the printed ones up to doubling c and k (DISPROOF.md)
--   - reading: 'it is clear how to modify our definitions to get the usual notion of a function f computable by a deterministic one-tape Turing machine' (p. 51) → M computes the value v at w within t steps: from w̄ it enters q_A within t steps with tape contents v (through an injective map of output symbols into Γ ∖ {B}) followed only by non-output symbols; reason: the page does not fix the output convention; a machine of Section 3 cannot print blanks, so squares it erases must carry a non-output symbol
--   - reading: Gödel numbers 'essentially letting the Gödel number be the concatenation of the entries of the table of transitions, with the # sign used as a separator … For details, see [13, pp. 102-103]' (p. 65) → one concrete numbering (MachM.godelNum): the naturals q₀, q_A, q_R, B, |K|, K, |Γ|, Γ and the table entries q, a, #options, (p, a', d)… in binary separated by #, read as the positive integer 1 c(x₁) c(x₂)… with c(0)=00, c(1)=01, c(#)=10; machines of M are MachM data (states and symbols naturals, input symbols the tape symbols 0 and 1, one or two ordered options per move, recognizing binary numerals); reason: the page fixes the numbering only up to this description; any numbering of this kind serves the paper's arguments
--   - reading: V(i, s, n): 'If on the kth step in the simulation, there is an option, then take the first (second) option if the kth digit in s is a 0 (1); if s is not of length at least k, then halt and reject' (p. 65) → GuidedAccepts: at most len(s) guided steps; step k takes option 1 or 2 by the kth digit of s when there are two options; reason: the length test is read as applying at every step (the proof of Theorem 21 bounds the simulation time by len(s))
--   - reading: t any standard one-one map from (Z⁺)³ onto Z⁺ with t, t⁻¹ ∈ Π ∩ Π₁ and a, b, c ≤ t(a, b, c) (p. 65) → t : ℕ+ × ℕ+ × ℕ+ → ℕ+ universally quantified under IsStdPairing: bijective, computed on the words a#b#c (binary, over {0,1,#}) by a function in Π and in Π₁, inverted on binary numerals by a function in Π and in Π₁, and bounding each argument; reason: the page does not say how triples are presented to a machine; t is quantified over every such map, as the page's 'any'
--   - encoding: Section 3 machine ⟨K, Γ, B, Σ, δ, q₀, q_A, q_R⟩ with Σ ⊆ Γ − {B}, δ defined on (K − {q_A, q_R}) × Γ^m, head positions 1 ≤ i_j ≤ len(α^j) + 1 (pp. 49-50) → structure NTM α: input alphabet a type α mapped injectively into Γ ∖ {B}; δ a total function on K × Γ^m whose values at q_A, q_R are never used (a step requires q ≠ q_A, q_R); 0-based head positions; tape ⟨0, _⟩ is tape 1; reason: Lean convention; the same machines, moves and computations
--   - encoding: finite structures with a nonempty finite universe; spectrum {n : ⟨n⟩ ⊨ ∃Tσ} (pp. 47-49) → finite structures carried by types in Type (FinStr); S ∪ T for disjoint S, T is Mathlib's sum language; spectrumOf T σ evaluated on the universe Fin n; reason: satisfaction is invariant under isomorphism, so the classes are the same
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Theorem 22, p. 66 (PDF 25)

import Definitions.hex_b4.hex_fc.Def_FaginSpectra_Universal
import Definitions.hex_85.hex_88.Def_FaginSpectra_Logic

set_option autoImplicit false

namespace FaginSpectra

/-- Theorem 22 (p. 66, PDF 25). For every standard pairing `t`, the class of spectra is closed
under complement iff the complement of the spectrum `UNIV₁` is a spectrum. -/
theorem theorem_22 (t : ℕ+ × ℕ+ × ℕ+ → ℕ+) (ht : IsStdPairing t) :
    SpecClosedCompl ↔ IsSpectrum (UNIV1 t)ᶜ := by sorry

end FaginSpectra
