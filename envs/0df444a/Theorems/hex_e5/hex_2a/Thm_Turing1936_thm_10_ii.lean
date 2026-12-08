-- Prove2me | Theorems.hex_e5.hex_2a.Thm_Turing1936_thm_10_ii
-- name    : Turing1936.thm_10_ii
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:37.92497+00:00
-- url     : https://prove2.me/theorems/e52ab400-849d-5618-b341-a0d5271c16ec
-- title:
--   §10 theorem (ii) (corrected: contradiction-free = no 𝔄 & F⁽ᴺ⁾ refutable) — functions defined recursively from computable functions are computable
-- statement:
--   If $\varphi(m,n)$ is a computable function of two integral variables (axiomatic sense, $K(x,y,z)$ meaning $\varphi(x,y)=z$) and $r$ is an integer, then $\eta$ is computable (first definition), where $\eta(0)=r$ and $\eta(n)=\varphi(n,\eta(n-1))$.
--
--   Differences from the source:
--   - reading: 'φ(m, n) is computable' (two integral variables; 'similar definitions may be given') → CompFn2Ax φ: the axiomatic definition with K(x,y,z) meaning φ(x,y) = z; reason: this is the definition the proof of (ii) uses (p. 257: '𝔄_φ is the axiom for φ(x,y)')
--   - correction: 'contradiction-free axiom 𝔄_φ' (§10, p. 254), i.e. −𝔄_φ not provable → ContradictionFree 𝔄: no 𝔄 & F⁽ᴺ⁾ is refutable (N = 0 is the paper's condition); reason: with only −𝔄 unprovable, 𝔄 = P & −F(u,u′) proves every 𝔄 & F⁽ᴺ⁾ → … for N ≥ 1, so every φ : ℕ → ℕ would be computable in the second sense; 𝔄 is only ever used with F⁽ᴺ⁾
--   - reading: 'η(n) is computable' → CompFn η (first definition); reason: the first definition is the defining one; their equivalence is defs_equivalent
--   - encoding: r an integer → r ∈ ℕ; reason: §10's functions take non-negative integer values
--   - reading: γ(α, n): the number of 1s between the n-th and (n+1)-th 0 of α, for n an integer → gammaFn, n = 0, 1, 2, …, the '0-th 0' being the start of α; reason: the paper does not say where n starts; with this convention every φ : ℕ → ℕ arises
--   - reading: provable in the restricted functional calculus 𝔎 (Hilbert–Ackermann 1931, ch. 3) → Provable: tautology instances, H–A axioms (e) (x)A→A(y) and (f) A(y)→(∃x)A, modus ponens, rules (γ); formulas over predicate variables of every arity, no equality or function symbols, free variables allowed; reason: same provable formulae as H–A's calculus (both are complete for first-order logic without equality); H–A's substitution rules are admissible for the schematic axioms
--   - reading: a-machine of §§1–2 (tape, scanned square, table; 'prints') → table in standard form (N1)–(N3) as a list of lines qᵢSⱼSₖXqₘ (at most one per (qᵢ,Sⱼ)), tape squares indexed by ℕ, start on square 0 in q₁, a missing line or a left move on square 0 is no possible move, a line prints Sₖ only when Sₖ ≠ Sⱼ; reason: §5 puts every table in this form and writes 'no printing' as PSⱼ; §11 numbers the squares u, u′, u″, … from the start square; the paper never fixes the tape's left end
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, §10 theorem (ii), p. 255

import Mathlib
import Definitions.hex_47.hex_d7.Def_Turing1936_Defines

/-!
# Turing (1936/37): `Turing1936.thm_10_ii`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- §10 theorem (ii) (p. 255): a function of an integral variable defined recursively in terms of
computable functions is computable: if `φ(m, n)` is a computable function of two integral
variables and `r` is an integer, then `η` is computable, where `η(0) = r`,
`η(n) = φ(n, η(n − 1))`. -/
theorem thm_10_ii (φ : ℕ → ℕ → ℕ) (r : ℕ) (hφ : CompFn2Ax φ) :
    CompFn (fun n => Nat.rec (motive := fun _ => ℕ) r (fun k ηk => φ (k + 1) ηk) n) := by sorry

end Turing1936
