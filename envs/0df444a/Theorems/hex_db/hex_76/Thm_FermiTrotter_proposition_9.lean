-- Prove2me | Theorems.hex_db.hex_76.Thm_FermiTrotter_proposition_9
-- name    : FermiTrotter.proposition_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:41:34.759279+00:00
-- url     : https://prove2.me/theorems/db76bc44-e6e0-585c-825a-da80959e40ea
-- title:
--   Proposition 9 — nested commutators are $\pm$-sums of at most $6^pp!$ number-preserving fermionic chains
-- statement:
--   Let $p\ge1$ and $\gamma\in\{0,1\}^{p+1}$. There is a list of at most $6^pp!$ pairs (sign $\pm1$, chain shape) with the following properties. Each chain has length $q\le p$ and is well formed. Its factors $B_{x,y}$, $C_{x,z}$ are $\sum_l\nu_{l,i}N_l$, $\sum_m\nu_{i,m}N_m$, $\nu_{i,i}I$ or fermionic subchains (80) with the link coefficients of p. 23. In each chain $\tau$ occurs $|\gamma|$ times and $\nu$ occurs $p+1-|\gamma|$ times. For every $n$ and all complex $\tau,\nu$ the nested commutator $[H_{\gamma_{p+1}},\cdots[H_{\gamma_2},H_{\gamma_1}]]$ ($H_0=V$, $H_1=T$) is the signed sum of the chain operators (79). Every chain and every factor $B_{x,y}$, $C_{x,z}$, at every depth, is number-preserving.
--
--   Differences from the source:
--   - reading: "a linear combination of fermionic chains" → a sum of chains with coefficients ±1, counted with multiplicity (the count 6^p p! includes repetitions); reason: the proof produces ±1 terms ((77)–(78)) and (99) uses exactly this; complex coefficients follow
--   - reading: B_{x,y}, C_{x,z} "depend on j, k" (footnote 9) → each factor is a function of its own index j_x (for B) or k_x (for C); reason: (80) shows the dependence is only through j_x, resp. k_x
--   - generalization: for the given Hamiltonian H, a decomposition into chains → one list of chain shapes, depending only on p and γ, valid for every n and all complex τ, ν; reason: the commutation rules (77)–(78) act on indices symbolically, so the proof yields shapes independent of n, τ, ν; the source statement is the instance at the given n, τ, ν
--   - generalization: the structure statement for the coefficient matrices τ, ν of an interacting-electronic Hamiltonian (Hermitian) → arbitrary complex τ, ν ∈ ℂ^{n×n}; reason: the expansion uses only the commutation relations (77)–(78) and bilinearity in τ, ν, which hold for any complex coefficients; Hermitian τ, ν are a special case
--   - encoding: chains (79) and subchains (80) written with ellipses → inductive Factor/Chain shapes with evaluation, τ/ν counts and well-formedness (Definitions FermiTrotter.Chains); row index x and link position x′_0 0-based; reason: a direct transcription of (79)–(80) with the product over x ordered as in Figure 2
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Proposition 9 (p. 22)

import Mathlib
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic
import Definitions.hex_d4.hex_56.Def_FermiTrotter_Chains

open scoped Matrix ComplexOrder

namespace FermiTrotter

/-- **Proposition 9** (structure of multilayer nested commutators, p. 22–23). For `p ≥ 1` and
`γ ∈ {0,1}^{p+1}`, the nested commutator `[H_{γ_{p+1}}, ⋯ [H_{γ_2}, H_{γ_1}]]` (`H_0 = V`,
`H_1 = T`) is a combination, with coefficients `±1`, of fermionic chains (79) of length `q ≤ p`
whose factors `B_{x,y}`, `C_{x,z}` are `Σ_l ν_{l,i}N_l`, `Σ_m ν_{i,m}N_m`, `ν_{i,i}I` or fermionic
subchains (80) (with the link coefficients `β`, `χ` of p. 23). There are at most `6^p p!` chains
(counted with multiplicity); in each, `τ` appears `|γ|` times and `ν` appears `p + 1 − |γ|` times,
`|γ| = Σ_s γ_s`. All `B_{x,y}`, `C_{x,z}` (at every depth) and the chains are number-preserving.
The chain shapes depend only on `p` and `γ`; the identity holds for every `n` and all complex
coefficient matrices `τ`, `ν`. -/
theorem proposition_9 (p : ℕ) (hp : 1 ≤ p) (γ : Fin (p + 1) → Fin 2) :
    ∃ L : List (ℤ × Chain),
      L.length ≤ 6 ^ p * p.factorial ∧
      (∀ sc ∈ L, (sc.1 = 1 ∨ sc.1 = -1) ∧ sc.2.WF ∧ sc.2.length ≤ p ∧
        sc.2.tauCount = gammaWeight γ ∧ sc.2.nuCount = p + 1 - gammaWeight γ) ∧
      ∀ (n : ℕ) (τ ν : Matrix (Fin n) (Fin n) ℂ),
        nestedComm τ ν γ = (L.map fun sc => (sc.1 : ℂ) • sc.2.eval τ ν).sum ∧
        ∀ sc ∈ L, IsNumberPreserving (sc.2.eval τ ν) ∧
          sc.2.ForallFactors (fun f => ∀ i, IsNumberPreserving (f.eval τ ν i)) := by sorry

end FermiTrotter
