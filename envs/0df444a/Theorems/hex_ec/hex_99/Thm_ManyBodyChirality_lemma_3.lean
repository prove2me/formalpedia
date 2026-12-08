-- Prove2me | Theorems.hex_ec.hex_99.Thm_ManyBodyChirality_lemma_3
-- name    : ManyBodyChirality.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:01.155509+00:00
-- url     : https://prove2.me/theorems/ec990620-1894-5664-ac66-095d37765c16
-- title:
--   Lemma 3 — an LU-string operator creates definite, opposite anyon charges
-- statement:
--   Let $\rho$ be the $\mathbb Z_d^{(k)}$ state ($k$ coprime to $d$) and let $\tilde N$ be an LU-string operator of depth $r$ and gate range $s$ for $\rho$ with endpoints $p,q$ (endpoint radius $c$). Let $L,R$ be the balls of radius $2rs+c$ around $p,q$ and $W_L,W_R$ loop stabilizers enclosing them within radius $\rho_1$. There is $D_0$, depending only on $r,s,c,\rho_1$, such that if the endpoints are at distance at least $D_0$, then for $\sigma=\tilde N\rho\tilde N^\dagger$
--   $$\mathrm{Tr}[W_L\sigma]=\omega^j,\qquad \mathrm{Tr}[W_R\sigma]=\omega^{-j}\qquad\text{for some }j\in\mathbb Z_d .$$
--
--   An LU-string operator therefore never creates superpositions of anyon charges, and its two endpoint charges are opposite.
--
--   Differences from the source:
--   - generalization: $d=3$, $j\in\{0,1,2\}$ → every $d\ge1$ and $k$ coprime to $d$, $j\in\mathbb Z_d$; reason: the proof (decoupling, eqs. (64)–(70)) uses only that loop stabilizers have $d$-th-root-of-unity spectrum; specializes to $d=3$
--   - reading: a fattened string operator obtained by conjugating a Pauli string with a depth-$r$ local unitary circuit (Section 3.1 setting $U\rho U^\dagger=\rho^*$) → an LU-string operator $V^\dagger N V$, $V$ a depth-$r$ range-$s$ circuit with $V\rho V^\dagger\in\{\rho,\rho^*\}$ and $N$ a Pauli string of $V\rho V^\dagger$; reason: covers the conjugated strings of Section 3 ($V=U$) and the Pauli strings of $\rho$ ($V=1$)
--   - generalization: Pauli string operators that are truncations of loop stabilizers → Pauli operators (up to a phase) supported in a disk of the torus (a ball of radius $R$, $4R<L$) and commuting with every $S_f$ and $g_e$ whose sites avoid the endpoint balls of radius $c$; reason: the disk condition keeps the strings contractible as on the paper's plane (a non-contractible closed string commutes with every $S_f$, $g_e$ but is a logical operator of the torus, not a string); this is the property of string operators the proofs use (p. 15); it includes every truncated loop stabilizer and the products of strings combined in eq. (103)
--   - reading: balls $L$, $R$ of radius $2r$ (depth units) and 'sufficiently long' strings → balls of radius $2rs+c$ in honeycomb graph distance ($s$ the gate range, $c$ the endpoint radius of the underlying string) and endpoints at distance $\ge D_0$ for some $D_0$ depending on $r,s,c$ and the outer radius $\rho_1$ of the loops; reason: the paper never pins these constants (proof p. 23 uses radii $\sim3r$, $\sim4r$); they are quantified existentially
--   - reading: loop stabilizers $W_L$, $W_R$ enclosing the balls → $W_F=\prod_{f\in F}S_f$ with $F$ containing every face meeting the ball and contained in the ball of radius $\rho_1$ (any $\rho_1$); reason: definition of 'enclosing' on the lattice
--   - reading: the honeycomb lattice of Definition 5 (no boundary condition stated) → the honeycomb torus with $L=3(m+1)$ faces per side; reason: the paper fixes no boundary condition; $3\mid L$ keeps the face 3-colouring and the bipartition global
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, pp. 22–23, Lemma 3, eqs. (62)–(63)

import Mathlib
import Definitions.hex_f7.hex_0f.Def_ManyBodyChirality_StringOps

open Matrix

namespace ManyBodyChirality

/-- **Lemma 3 (Anyon charges)** (arXiv:2606.20472v1, pp. 22–23, eqs. (62)–(63)). Let `Ñ` be an
LU-string operator of depth `r` (gate range `s`) for the `ℤ_d^{(k)}` state `ρ` with endpoints `p`,
`q`, let `L`, `R` be the balls of radius `2rs + c` around the endpoints and `W_L`, `W_R` loop
stabilizers enclosing them. If the endpoints are far enough apart, then for `σ = ÑρÑ†` there is
`j ∈ ℤ_d` with `Tr[W_L σ] = ω^j` and `Tr[W_R σ] = ω^{-j}`. -/
theorem lemma_3 (d : ℕ) [NeZero d] (k : ℤ) (hk : Int.gcd k d = 1) :
    ∀ r s c ρ₁ : ℕ, ∃ D₀ : ℕ, ∀ (m : ℕ) (Nt : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ)
      (p q : Vert m), IsLUString d k m r s c Nt p q → D₀ ≤ hdist p q →
      ∀ FL FR : Finset (Face m), Encloses FL p (2 * r * s + c) ρ₁ →
        Encloses FR q (2 * r * s + c) ρ₁ →
        ∃ j : ZMod d, chargeExp d k m FL Nt = omega d ^ j.val ∧
          chargeExp d k m FR Nt = omega d ^ (-j).val := by sorry

end ManyBodyChirality
