-- Prove2me | Theorems.hex_ef.hex_6a.Thm_QReadingCap_corollary_3
-- name    : QReadingCap.corollary_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:53.107863+00:00
-- url     : https://prove2.me/theorems/ef6a4063-1e41-50a6-9989-eb7f3babd92c
-- title:
--   Corollary 3 — energy-constrained reading capacity of a beamsplitter memory cell is at most $2g(N_S)$
-- statement:
--   Let $N_S\ge0$ and let $\mathcal B_X=\{\mathcal B^x\}_{x\in X}$ ($X$ finite, nonempty) be a beamsplitter memory cell: $\mathcal B^x$ is the pure-loss channel of transmissivity $\eta_x\in[0,1]$ followed by the phase rotation $e^{i\varphi_x\hat n}$, on the single-mode Fock space. Then its energy-constrained reading capacity (adaptive protocols with separable registers in which every call's input on $B'$, averaged over the messages, has mean photon number at most $N_S$) satisfies
--   $$C(\mathcal B_X,\hat H,N_S)\le2g(N_S),\qquad g(y)=(y+1)\log_2(y+1)-y\log_2y .$$
--
--   Differences from the source:
--   - reading: beamsplitter memory cell, x = transmissivity η and phase φ ([63, Eqs. (5)–(6)]) → bsCell: phaseRot φ_x ∘ pureLoss η_x (vacuum in the unused port); reason: the paper's (V.84) uses output energy η Tr{ρĤ}, i.e. pure loss followed by a phase (BRIEF reading)
--   - reading: 'defined in the obvious way, such that the average energy of the input to each call of the memory is bounded from above by N_S' → for every call i: (1/|M|) Σ_m Tr[n̂ ρ^{i,m}_{B′_i}] ≤ N_S; reason: per-call average over messages (BRIEF reading)
--   - reading: g(y) := (y+1) log(y+1) − y log y → logarithm base 2, 0 log 0 = 0; reason: entropies are in bits ((II.5)) and g(N_S) is the entropy of θ(N_S)
--   - encoding: registers of the reader → ℓ²(ℕ) in every round; reason: every separable register embeds isometrically in ℓ²(ℕ)
--   - reading: an (n, R ∓ δ, ε) code (Definitions 7, 9) → a protocol with n calls, m messages, (1/n) log₂ m ≥ R ∓ δ and success probability ≥ 1 − ε; reason: log₂|M| = n(R ∓ δ) exactly is rarely attainable (|M| an integer); the rate-at-least reading is the standard one (BRIEF reading)
--   - encoding: capacity = supremum (infimum) of a set of real rates → sSup / sInf of the rate set in EReal (sInf ∅ = ⊤); reason: Lean convention avoiding the junk values of sSup/sInf on ℝ; same values
--   - encoding: alphabet X = {1, …, |X|}, |X| a positive integer → a nonempty finite type χ; reason: relabelling; same instances
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Corollary 3

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_ee.hex_69.Def_QReadingCap_Operators
import Definitions.hex_0f.hex_56.Def_QReadingCap_Divergences
import Definitions.hex_67.hex_58.Def_QReadingCap_Protocols
import Definitions.hex_ce.hex_a5.Def_WildeQIT_EntManip_IsLOCC
import Definitions.hex_2b.hex_9f.Def_QReadingCap_CellClasses
import Definitions.hex_a7.hex_be.Def_QReadingCap_Examples
import Definitions.hex_07.hex_20.Def_QReadingCap_Bosonic

/-!
Das, Wilde, *Quantum reading capacity: General definition and bounds*, arXiv:1703.03706v3.

Corollary 3 (p. 11, (V.86)): "The energy-constrained reading capacity of a beamsplitter memory
cell B_X = {B^x}_{x∈X} is bounded from above as C(B_X, Ĥ, N_S) ≤ 2g(N_S), where θ_{N_S} is a thermal
state (VI.33) such that Tr{Ĥθ_{N_S}} = N_S and g(y) := (y + 1) log(y + 1) − y log y."
-/

open scoped Matrix ComplexOrder Kronecker

namespace QReadingCap

theorem corollary_3 {χ : Type} [Fintype χ] [Nonempty χ] (η φ : χ → ℝ)
    (hη : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (NS : ℝ) (hNS : 0 ≤ NS) :
    energyConstrainedCapacity (bsCell η φ) NS ≤ ((2 * gEnt NS : ℝ) : EReal) := by sorry

end QReadingCap
