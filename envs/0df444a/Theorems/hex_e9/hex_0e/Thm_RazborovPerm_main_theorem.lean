-- Prove2me | Theorems.hex_e9.hex_0e.Thm_RazborovPerm_main_theorem
-- name    : RazborovPerm.main_theorem
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:15.171133+00:00
-- url     : https://prove2.me/theorems/e90e99de-e6a1-58e7-9c16-17922b68515e
-- title:
--   The Main Theorem: $L^+_f\ge\rho(f,\mathfrak M)$ for every monotone $f$ and regular lattice $\mathfrak M$
-- statement:
--   Let $f(x_1,\dots,x_n)$ be a Boolean function and $\mathfrak M\subseteq\mathcal P^+(B_n)$ a regular lattice.
--
--   1. For every monotone network $S$ realizing $f$ there are elements $M,M_i,N_i$ ($1\le i\le t(S)$) of $\mathfrak M$ with $M\subseteq A(f)\cup\bigcup_{i}\delta_-(M_i,N_i)$ and $A(f)\subseteq M\cup\bigcup_i\delta_+(M_i,N_i)$, where $t(S)$ counts all vertices of $S$, inputs included.
--   2. If $f$ is monotone, $L^+_f\ge\rho(f,\mathfrak M)$.
--
--   Differences from the source:
--   - generalization: networks (2): each gate has two incoming edges from two vertices of smaller index, the output w* = w_t has out-degree 0 → straight-line programs: a gate may read the same vertex twice and the output may be any vertex (an input or a gate); t(S) still counts the n variable inputs, the two constant inputs and every gate; reason: every network of the paper is such a program with the same t(S), so the statement for the larger class implies the paper's
--   - encoding: L⁺_f ≥ ρ(f, 𝔐) → clause 1: every network S realizing f gives witnesses of (5)–(6) with t = t(S); clause 2: ρ(f, 𝔐) ≤ L⁺_f for monotone f, both as sInf over ℕ; reason: ρ is the least t with witnesses and L⁺_f the least t(S); clause 1 is the content of the inequality and does not depend on sInf ∅ = 0, clause 2 is the printed inequality (both sets are nonempty for monotone f)
--   - encoding: f monotone → hypothesis of clause 2 only; clause 1 quantifies over networks realizing f; reason: a function realized by a monotone network is monotone, so clause 1 covers the same functions
--   - encoding: ⊔, ⊓ the lattice operations of 𝔐 → least upper / greatest lower bound inside 𝔐 under ⊆, chosen when it exists; reason: a regular lattice has unique joins and meets, so the chosen ones are the paper's
--   - encoding: f(x_1, …, x_n), R = {e_1, …, e_n}, B_n = 𝒫(R) → variables indexed by an arbitrary finite type ι (n = card ι), f : (ι → Bool) → Bool, B_n = Finset ι; reason: a relabelling of the n variables; ι = Fin n is the paper's case and every finite ι is in bijection with it
-- source:
--   Razborov, Math. Notes 37 (1985), The Main Theorem (Sec. 1), p. 487

import Mathlib
import Definitions.hex_85.hex_f2.Def_RazborovPerm_Network
import Definitions.hex_5f.hex_71.Def_RazborovPerm_RegularLattice

set_option autoImplicit false

namespace RazborovPerm

/-- The Main Theorem (Razborov, Math. Notes 37 (1985), p. 487): for every monotone Boolean function
`f` of the variables `ι` and every regular lattice `𝔐 ⊆ 𝒫⁺(Bₙ)`, `L⁺_f ≥ ρ(f, 𝔐)`.

Stated in two clauses: (i) every monotone network `S` realizing `f` yields elements `M, Mᵢ, Nᵢ`
(`1 ≤ i ≤ t(S)`) of `𝔐` satisfying (5)–(6) with `t = t(S)` (all vertices, inputs included);
(ii) if `f` is monotone, `ρ(f, 𝔐) ≤ L⁺_f`. -/
theorem main_theorem {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool)
    (𝔐 : Set (Set (Finset ι))) (h𝔐 : IsRegularLattice 𝔐) :
    (∀ S : MonotoneNetwork ι, S.Realizes f → HasDistanceWitness f 𝔐 S.size) ∧
      (Monotone f → distance f 𝔐 ≤ monotoneComplexity f) := by sorry

end RazborovPerm
